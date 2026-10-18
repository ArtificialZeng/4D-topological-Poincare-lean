# Actual capped space: both end inclusions have proper homotopy inverses

The new endpoint is

```lean
Poincare4D.ProperCobordism.exists_actual_proper_capped_cobordism
```

in `round3/ActualProperCobordism.lean`. Its only geometric assumptions are the original ones:
`[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]`, `h : M ≃ₕ Sphere4`, and a specified `p : M`.

It constructs the actual puncture `P = ({p}ᶜ : Set M)` and a nonempty open `U ⊂ P`, with a literal closed-ball embedding `b : Disk 4 → P`, `IsClosedEmbedding b`, and `b '' diskInterior 4 = U`. It also constructs an actual `OpenPartialHomeomorph P Euclidean4` whose source is U and target is the Euclidean unit ball. Thus U is a real chart ball in the same P, not a supplied end certificate.

The space is the literal subtype

```lean
CappedCylinder U := {z : P × unitInterval | z.2 < 1 ∨ z.1 ∈ U}
```

and `capped_eq_union` proves exact equality with

```lean
(univ ×ˢ Iio (1 : unitInterval)) ∪ (U ×ˢ {1})
```

The maps `bottom U` and `top U` are exactly `x ↦ (x,0)` and `u ↦ (u,1)` into this subtype. For **each** inclusion i, the endpoint constructs an actual continuous inverse r and homotopies

```lean
L : (r.comp i).Homotopy (ContinuousMap.id _)
R : (i.comp r).Homotopy (ContinuousMap.id (CappedCylinder U))
```

with separate `IsProperMap i`, `IsProperMap r`, `IsProperMap L`, and `IsProperMap R` proofs. All four inverse homotopies across the two ends are proper **on their entire closed time cylinders**.

This proves the requested actual end-equivalence geometry. It is not a theorem that W is homeomorphic to P×I, and it does not assert a compatible smoothing or package a full smooth proper h-cobordism.

## Exact repair and escape control

The first tested formula was the positive repair, not the nonproper projection. For the standard Euclidean cap `ball 0 1`, set

```text
d(x,t) = 1 − t · min(‖x‖,1)
r(x,t) = d(x,t)⁻¹ • x.
```

`capDen_pos` proves d>0 at every point of the actual capped subtype. If t approaches 1 at a deleted top point with norm at least one, d approaches zero and the radial coordinate escapes. At an included top point of norm less than one, d=1−norm remains positive. The exact inverse coefficient is

```text
s(y,t) = max(1−t, 1/(1+t‖y‖)).
```

`capScale_capRadial` and `capDen_capUnradial` prove both scalar inverse identities in both radial regimes, including t=1. `standardCapEquiv` therefore constructs an explicit homeomorphism of the **standard Euclidean capped model** with `Euclidean4 × I`. This model calculation neither assumes nor proves a homeomorphism of the original P with Euclidean4.

In these product coordinates, slide only the compact interval coordinate. `proper_product_slide` proves properness of the entire time-cylinder map from its unchanged spatial coordinate and two compact interval factors. Conjugation through the explicit homeomorphism gives the model's proper endpoint inverses and full homotopies (`StandardCapEnds.lean`).

The actual bottom inverse is concretely

```text
r₀ = G ∘ capRadial ∘ capLift F,
```

where F and G are the actual round-two maps after affine cap normalization. The actual top inverse is

```text
r₁ = capRestrictionEquiv.symm ∘ capTopInverse ∘ capLift F.
```

Neither is ordinary spatial projection. A continuous spatial projection is used only as a left inverse to show the bottom inclusion itself is proper; it is never asserted to be proper or used as the proper inverse.

## Actual cap selection and uniform lift

`ActualCapControl.lean` consumes the proved actual core equivalence and the round-two maps. In the Euclidean tail coordinates choose the explicit ball `ball (EuclideanSpace.single 0 3) 1`. Its whole **closed** ball has norm greater than one, so it lies strictly inside the region where the old F and G are exactly inverse.

- Define U as the actual inverse image of that ball under F.
- Core images have norm at most one, so U is disjoint from the compact core.
- The puncture inverse homotopy is re-extracted from the already proved core-family extension, retaining both its core-image formula and its identity on the full chart tail. No core contractibility or relative-core geometry is rederived.
- Consequently every time of that homotopy preserves U as an **exact preimage**, in both directions. This is stronger than just mapping U into U.
- Normalize the selected ball by a Euclidean translation. The resulting F and G have exact preimage identities for the unit cap, while their composite homotopy remains the same proper homotopy up to its proved endpoint cast.
- `b v = G v` in normalized coordinates is injective because `F(G v)=v` on the whole closed unit ball. Its compact source and Hausdorff target give a closed embedding; its interior image is proved exactly U. The partial chart is constructed from the same actual maps and their exact inverses on U.

`capLift` is the real product map `(x,t) ↦ (F x,t)` restricted to the capped subspaces. `proper_capLift` proves properness by an **exact equality** between the lifted compact preimage and the ambient proper-product compact preimage.

`capFamily` is the real family `(s,(x,t)) ↦ (H(s,x),t)`. `proper_capFamily` proves properness of **I × W → W**. The ambient map is a product of the proper full H with the compact height coordinate, reassociated by a genuine homeomorphism. Exact cap-preimage control identifies its compact preimages with those of the actual restricted family. Thus escape at the deleted face is covered, uniformly in s.

`CappedEndTransfer.lean` constructs each inverse and its two homotopies. The W-side homotopy first moves id to the lifted G∘F using the reversed actual core-supported homotopy, then applies G to the standard repaired endpoint homotopy after F. `proper_homotopy_trans` controls the concatenation using the compact spatial projections of **both full compact preimages**; it does not infer uniform properness from time slices. The top cap restriction is an actual homeomorphism induced by the exact chart-tail inverses.

## Source and evidence

All new work is in `round3/`:

1. `StandardCappedCylinder.lean`: real capped subtype, repaired radial coordinates, explicit standard model homeomorphism.
2. `StandardCapEnds.lean`: both proper standard inverses and uniform homotopies.
3. `CappedMaps.lean`: exact cap lifts and full-cylinder proper family lift.
4. `ActualCapControl.lean`: actual chart ball and cap-control identities from the original hypotheses.
5. `ProperHomotopyControl.lean`: reversal, fixed proper pre/post-composition, and uniformly proper concatenation, immediately consumed below.
6. `CappedEndTransfer.lean`: actual end inverse constructions.
7. `ActualProperCobordism.lean`: original-hypothesis endpoint and exact literal subset equality.

Read the requested `research/core_casson_target/ORIGINAL_SPACE_BRIDGE.md` and Freedman's supplied paragraph at `research/sources/freedman1982.txt` lines 406–423 (printed p.366 Corollary 1.2). The naive W projection is not used as a proper retraction. No R-factor cancellation or global homeomorphism of P is assumed.

Reproduce from this worker directory:

```sh
python3 round3/verify.py
```

The gate deletes **only round3/objects/**, then compiles all eighteen complete sources: seven new round-three files plus all eleven frozen round-two/core prerequisite files from source, with every output in round3. It queries all 118 public declarations (56 new in round three). Its source/object/configuration provenance is in `round3/evidence/`; exact old cache reuse is recorded module by module. Old package/reference/canonical/toolchain objects are reused read-only, not described as freshly rebuilt. No research object prefix is reused as proof evidence.

`round3/frozen-earlier-artifacts.json` records 61 earlier proof/evidence/output files and the gate checks every hash. No round-one or round-two source, proof, gate, evidence, progress or handoff was edited. No spawning, extra terminals, background automation, configuration changes, commits, pushes or publication. Root independent review remains separate from this author check.

**Final author gate PASS.** All 18 complete source compiles have zero diagnostics and warnings; all 118 public declarations (56 new here) were queried; only `propext`, `Classical.choice`, and `Quot.sound` occur. The 5920-source import closure, 5956 total source/configuration/script records, and 5902 reused old object hashes stayed unchanged. All 61 frozen earlier artifact hashes match. Full results are in `round3/evidence/verification.json` and `round3/PROGRESS.json`. No compiler remains live.

## Exact remaining obligations

For the requested two end proper homotopy equivalences on the real W, no geometric input remains assumed in the final theorem. Independent root review remains.

For the original Freedman/Poincare route, the following are **not** asserted by these sources:

- A compatible smooth structure on P; this is still an explicit separate missing ingredient.
- A formal smooth manifold-with-boundary structure on W, including its precise boundary-face interfaces. If P is compatibly smoothed, the fact that W is an open subset of P×I is the natural next construction, but it is not claimed as a proved theorem here.
- Explicit simple-connectivity / simple-connectivity-at-infinity instances for W required by the chosen proper h-cobordism consumer. Proper end equivalences have been constructed, but those transports are not packaged in this batch.
- The deep five-dimensional proper h-cobordism product theorem, Casson/DET/relative marking geometry, or its full actual consumer.
- A homeomorphism W≃P×I, Euclidean recognition, the original Poincare theorem, or a valid submission.

`full_original_theorem_proved=false`; `submitted=false`.
