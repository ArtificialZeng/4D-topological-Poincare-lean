# Independent review: actual cap neighborhoods across all cap seams

**FINAL PASS — four complete fresh sources / all 58 public declarations.** All four source bodies, all 42 private helpers, HANDOFF and the frozen author evidence were read. No mathematical error, assumed local-flatness conclusion or hidden disk-neighborhood existence input was found. The result concerns both entire caps of the **old actual finite spanning disk** and every point of their complete cap/parent seam circles, for `sign : Fin 1 → Bool` of either sign.

It is not a global neighborhood theorem for the entire disk, an ambient unknotting theorem, or a full retained-solid-torus/framing comparison.

## Frozen inventory and independent execution

| Source | Public | Private | SHA-256 |
|---|---:|---:|---|
| `ActualCapNeighborhood.lean` | 21 | 9 | `ea1da0feb166691f3f50fa647e60c20d227e908fe5811098b3383f22998c393e` |
| `CapProductAcrossSeams.lean` | 16 | 22 | `9c4fbca60a095b765396036f08a2e596eb1a93c49dbf5fba911ab30f95f0f4b1` |
| `FiniteCapSeamConsumer.lean` | 8 | 4 | `322dd05cc22a26191dc492741609664d69b4dee10b8e4edb5e2efbd90f0fb559` |
| `AmbientCapCharts.lean` | 13 | 7 | `8b6cd684b239e905d3eef2a9af9c9ff6a4064064474f32ff8410d729b74af81a` |

Execution **69856** completed with exit **0**. Each whole source was compiled into a new empty `evidence/objects/` in dependency order, with an empty diagnostic log and zero warnings. Every public definition, abbreviation and theorem was individually queried, and each of the 58 queries uses exactly `Classical.choice`, `Quot.sound` and `propext`. The independently parsed inventory agrees exactly with the author's list. There is no new structure with unaudited desired-conclusion fields.

The machine result is `evidence/verification.json`; commands, logs, inventory, import resolution and axiom details are retained alongside it. `verify.py` is the reproducible independent checker.

## Genuine boundary caps, not substituted interior caps

For generic r > 0 and v in [-r/2,r/2], the actual normal endpoint is

```text
edge_b(v) = (±sqrt(r²-v²), v).
```

The square-root argument is strictly positive throughout this closed interval. `ActualCapNeighborhood` proves `norm(edge_b(v)) = r`, not merely an upper bound. Thus `capProduct` maps the **whole original unit child disk** at a point on the actual normal-circle boundary. These are boundary caps in the actual small-radius Filled model. At v = 0, `edge_zero` and `capProduct_middle` give exactly the old `GeneratorCompression.capMap`, including both Bool labels.

The outward parent continuation is the actual full protected tube, at the unchanged longitude and normal parameter

```text
(±(sqrt(r²-v²) + ηt), v),  t in [0,1],
η = (min(protectedRadius, outsideRibbonRadius) - r) / 4.
```

Its norm is at least r and at most r+η. Positivity and the protected/ribbon bounds are proved from the genuine strict radius inequalities. Consequently it avoids the removed **open** tube, while remaining in the real protected full-tube domain. `injective_stripPoint` recovers v, the sign label, and t, using positivity of the half chord and η; no different leaf or opposite-cap collision is suppressed.

At line 299, `capProduct_parentCollar_seam` is an equation for **every** longitude and v. It uses the actual filled adjunction coherence and the literal normal endpoint formula. It does not omit the periodic joining longitudes or replace a whole seam with one core point.

## Every product point lies on the actual cancelled sphere

The whole child part lies in the cancelled S3 because its normal endpoint has norm exactly r, regardless of its first disk parameter. This includes all child-disk interiors and edges.

For the parent part, `parent_mem_sphere_of_not_openTube` at line 224 is derived, not a desired boundary hypothesis. In the actual parent annulus-times-normal-disk coordinates, a point with strict annular height and normal norm below r is ambient interior. The new `interior_annular` proves this using a genuine open annulus-times-disk subset of the embedded parent range. Such a point cannot be an actual physical parent-boundary point by the previously reviewed invariance-of-domain boundary theorem. Height one with normal norm below r would be an actual open-tube point, also excluded. Therefore the remaining parent point is on the exposed annular end or on the normal edge, precisely the alternatives giving the actual cancelled sphere equation.

Thus sphere membership is verified for all representatives of the concrete product, not inferred from belonging to the old page or only checked on its central slice.

## Actual whole quotient product and complete cross fibers

`CapProductAcrossSeams` has the concrete source

```lean
Bool × closedBall (0 : ℂ) 2 × Icc (-r/2) (r/2)
```

It covers this by the entire inner unit disk and the literal shell `(1+t) • circlePoint θ`, for t in [0,1]. The cover is proved surjective using actual polar reconstruction for every disk parameter outside the unit disk. Compactness gives the cover's quotient-map property.

Both cover maps are injective. Their full cross-fiber condition is exactly: same cap label, same v, shell time zero, and the inner disk point equal to the shell's complete circle parameter. The corresponding equality of actual cap/parent maps is derived through the original filled adjunction's full fiber theorem and the actual protected tube injectivity. The normal-strip injectivity then recovers every label and parameter. All four sum-branch combinations are checked in `pieces_fibers`.

The continuous actual pieces consequently descend to `seamProduct` at line 228. Its injectivity is proved from those **both-direction** fiber equivalences and surjectivity of the whole cover, before compact-to-Hausdorff closed embedding is applied. No collar or product-neighborhood existence assertion is supplied as input.

## Exact intersection with the entire old disk

`seamProduct_mem_compression_iff` at line 416 proves

```text
seamProduct(b,x,v) is in the whole old compression image  iff  v = 0.
```

The backward direction constructs a representative in the actual old compression for every central-slice point, including the full parent ribbon beyond the seams. For that ribbon it uses the old exact whole-tube/page theorem at the slightly larger bound r+η, whose numerical hypotheses are proved.

The forward direction considers every representative of the entire compression. Cap/cap coincidences are handled by injectivity of the varying cap product; cap/kept and parent/cap coincidences use the complete original adjunction fibers; parent/kept coincidences reduce by original parent injectivity to the old exact marked-page membership criterion. That criterion is imaginary-normal-coordinate zero on the full actual protected tube. This rules out hidden old disk sheets in the product, rather than merely showing that its middle slice is contained in the disk.

`sphereSeamProduct_mem_disk_iff` transports this equivalence through the injective actual cancellation homeomorphism. `FiniteCapSeamConsumer.finiteSphereProduct_mem_spanningDisk_iff` then uses the **old** `finiteSpanningDisk`, whose range equals the full old sphere-compression range because the old intrinsic disk homeomorphism is surjective. The new product is not paired with a newly chosen or replacement spanning disk.

## Same original finite Filled model and same chosen sphere coordinate

The finite consumer discharges positivity, the protected bound and the strict ribbon bound using `smallRadius (FiniteSingleCancellation.tubeRadius sign)`. The final finite statements have only sign and actual product parameters as inputs.

`finiteFilledProduct` is explicitly the new actual small-filled product followed by `finiteToSmallFilled.symm`, so its target is the **same original `FiniteSingleCancellation.Filled sign`**. `finiteBallCoordinates_finiteFilledProduct` proves its pointwise image is the corresponding new sphere product under the **same** `GeneratorCompressionSphere.finiteBallCoordinates` used by the old spanning disk. The following membership theorem states the clean intersection back in that original Filled domain.

This uses an actual inverse and its apply/symm formula. No equality is asserted with the separately chosen older `FiniteSingleCancellation.cancellationBall` coordinate. The existing supported filled-radius homeomorphism, already independently reviewed in the old 39-source chain, is the explicit comparison; radius or child-boundary coordinates are not silently changed.

## Ambient S3 charts and complete closed cap edges

`AmbientCapCharts` constructs an explicit E3 ≃ ℂ × ℝ coordinate homeomorphism. For each cap label it restricts the actual product to the open domain

```text
|x| < 2,  -r/2 < v < r/2.
```

The parameter embedding followed by the constructed sphere-product embedding is injective and continuous. The source is genuinely open in E3 and the target is the actual three-sphere. `isOpenEmbedding_chartMap` at line 81 applies the existing dimension-three invariance-of-domain theorem to prove its image open. Openness and local flatness are therefore conclusions of the construction, not assumptions on the original disk.

`capChart` is the inverse of this open embedding, composed with the actual open-domain inclusion into E3. `capChart_disk_iff` at line 109 proves, for **every** sphere point in its full open source,

```text
x is in range(old finiteSpanningDisk sign)  iff  (capChart sign b x) 2 = 0.
```

The coordinate is exactly v, so the equivalence follows from the already proved whole old-disk intersection, not a newly assigned flatness label. `originalCapParameter` uses the old `finiteCompressionHomeomorph`; `originalCap_value` proves its actual value on that old disk is the middle leaf of the constructed product. Every p in `Bool × HandleDisk` is covered: |p.disk| ≤ 1 < 2 and v = 0 is strict in the transverse interval. In particular **all points of the attaching circle |p.disk| = 1** lie inside the open ambient chart, not on its source boundary.

The terminal `originalCap_local_flat` at line 189 genuinely combines the constructed chart, containment of that precise old cap point, and the entire-source plane-membership equivalence. Its only inputs are sign and the old closed cap parameter. The same two charts cover the two complete old caps and extend across their entire parent seams. They do not purport to chart the outside boundary of the whole spanning disk.

## Exact dependency replacement and hash evidence

The author gate's old-chain-pending wording is historical. Before this review, the old 39-source chain had completed this reviewer's accepted independent semantic and fresh/625-query gate. This A6 gate replaces **all 39 author old-chain objects** with those accepted independent outputs, verifies their frozen source hashes and successful build commands, and records the actual replacement paths.

All research fallback paths are removed apart from those independent old39 objects and the exact **12-object old prerequisite whitelist** inherited from that accepted review. The 12 remaining older normalization/cancellation objects are explicit frozen reused prerequisites, not newly re-reviewed or rebuilt here. Every selected alias, underlying object hash and source hash matches that whitelist. No round-one through round-five object is imported. All four A6 author objects are excluded as compilation fallbacks; hashing their frozen artifact bytes for the author's static checkpoint is not using them as proof inputs.

The actual recursive source closure, including automatic Init, is **6285 headers**, with **6281 selected reused objects**. The module/source choices agree with the author's actual resolution; the deliberate old39 object substitutions are recorded in `cache-reuse.json` and `freeze-input.json`. **12734 source/object/configuration/toolchain/control hashes** agree before and after. All frozen static A6 artifacts also match the supplied `FREEZE.json` at both ends. There are no unresolved imports, missing objects, forbidden proof tokens or new-module fallback objects.

Only this assigned peer directory was written. No author source/freeze/evidence, old cache, canonical/reference source or configuration was edited. No extra agent was launched.

## Remaining geometric boundary

Accepted: actual ambient flat charts for both whole old cap disks, every cap/parent attaching-circle seam, and the covered portions of their outward parent ribbons, with the exact whole-old-disk plane equation.

Still unproved: ambient charts covering the remaining Hopf-band and outside-page regions and the original outer disk boundary; a coherent ambient product neighborhood of the **entire** old disk including boundary half-plane charts; an ambient disk/unknotting homeomorphism; setwise and then fully parametrized comparison of the entire retained corrected solid torus; the relative Kirby zero-framing identification. No arbitrary finite-kink, Casson-standardness, DET or original Poincare conclusion is established by this checkpoint. The author HANDOFF's stated limits are honest.
