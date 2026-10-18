# Independent review of the native regular-slab field producer

Review status: **PASS**. The full semantic read, independent native build, declaration audit, and final input-lock comparison passed. No mathematical blocker was identified in the claimed field construction. I authored none of the five reviewed sources. This review makes no flow, slab-homeomorphism, full crossing, or Poincare completion claim.

## Exact object and assumptions

The central producer is `Poincare4D.RegularSlabFields.exists_compact_native_regular_slab_field` in `CompactRegularSlabField.lean:210`. Its domain is the literal `ProperCobordism.CappedCylinder (U : Set P)`, using `CappedBoundary.cappedChartedSpace U`. The tangent model remains `J = (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)`. The output field is a section of `TangentSpace J z` on that W. The scalar derivative is the actual `mfderiv J 𝓘(ℝ,ℝ)`, followed by `NormedSpace.fromTangentSpace`. Height is the original `BoundaryCompatibleSeed.height U`.

The assumptions are a genuinely smooth Hausdorff P, an open U, the original smooth g/f₀/f₁, exact original end restrictions, actual open neighborhoods NB/NT with the original bottom/top formulas, a compact exhaustion of W, compactness of the exact band `g ⁻¹' Icc a b`, and genuine noncriticality of each of g/f₀/f₁ throughout its corresponding closed band. The compact exhaustion supplies sigma compactness. No field, lift, flow, neighborhood inverse, or product conclusion is supplied as an assumption. The core theorem allows any a,b; the final consumer requests a<b.

The final consumer still explicitly accepts the puncture charted structure c and its compatible smoothness certificate hc. It does not construct that smoothing. It installs the inherited product/open-subspace native structure on W. No boundaryless instance for W or J is introduced. The boundaryless theorem called to build normalized end fields is instantiated only on the boundaryless end model `𝓘(ℝ,Euclidean4)`, on P or the actual open U.

## Five-source semantic read

- `RegularSlabFields.lean:20–188`: `horizontalLift` is literally `(V q.1,0)` in the native product tangent space, including both interval endpoints. Its smoothness uses the actual tangent-product equivalence and the zero section of the halfspace model. The derivative identity for `f(q.1)+r(q.2)` annihilates the normal contribution. `exists_local_horizontal_transport` constructs a real end field from noncriticality, then transports it through an actual partial diffeomorphism. Eventual equality on a genuine open neighborhood transfers both dg=-1 and the original height derivative zero.
- `ActualRegularSlabField.lean:36–98`: the bottom uses the open-subtype chart of the actual capped cylinder. The top uses the actual U×I chart, verifies its image is in W using membership in U, and checks `g=f₁+1-t`. Both local fields have zero height derivative on their entire open neighborhoods, rather than only at a chosen center. No side or endpoint is removed from W.
- `InteriorRegularSlabField.lean:13–66`: interior coordinates have source contained in `J.interior W`. The chain rule transfers genuine noncriticality to a Euclidean chart; a direction with nonzero derivative and an actual open neighborhood are obtained. The existing directional-chart construction is pulled back to W. Its neighborhood avoids the entire native boundary. It does not put a boundaryless atlas on W.
- `CompactRegularSlabField.lean:13–175,189–283`: local native fields are glued with a smooth partition of unity subordinate to neighborhoods inside one relatively compact open set. This supplies global smoothness and compact topological support. Linearity gives `dg(V)=-∑ρ`, with ∑ρ=1 on the exact original band and 0≤∑ρ≤1 globally. The second linear equation for height is preserved term by term. At an end, local end fields annihilate height; interior-supported terms vanish there. The boundary is exactly the union of the original bottom/top ranges by the inherited native boundary theorem. The construction uses K=`g ⁻¹' Icc a b` without changing g, a, b, or its source. Finally dg=-1 rules out V=0 at each original band point.
- `ActualRegularSlabConsumer.lean:33–140`: the frozen actual joint-handles supplier is invoked once and its witnesses are returned directly. Compactness of the exact requested closed g-band follows from the supplied compact b-sublevel and continuity. The new field property is then appended to the same witnesses.

The source-level predicate `HasNativeRegularSlabField` explicitly asserts all six requested controls: smooth native section; compact tsupport; dg(V)=-1 throughout the entire original closed slab; dg(V)∈[-1,0] on all W; derivative of original height zero on both actual ends; and V≠0 at every original slab point. These are propositions proved by the producer, not extra inputs in its consumer.

## Consumer preservation and nonvacuity

A literal whitespace-normalized signature comparison against `ActualJointSlabHandles.exists_actual_joint_slab_handles` passes: the old theorem's entire conclusion is unchanged, followed by the sole additional conjunct `HasAllNativeRegularSlabFields U g f₀ f₁`. `semantic-preservation.json` records the comparison and direct witness-constructor checks.

In particular the consumer retains nonempty U, its Euclidean homeomorphism witness, the actual disk cap closed embedding and patch, the same W, its contractibility/simple connectivity/simple connectivity at infinity, the exact end retractions and relative homotopies a,b,R,S, their properness, the original compact exhaustion K, the same g/f₀/f₁, compact sublevels and lower bound, all Morse/finiteness/end-form statements, and the same ℓ/D common-regular exhaustion. Both K-step and D-step `StepControl` assertions are unchanged. Reading the actual `ControlledExhaustion.StepControl` definition confirms its five conditions: the two full-time tail avoidance assertions, contraction of W loops outside the earlier compact set, and the corresponding two end-loop contraction assertions. Native separated charts, interior slabs, both end Morse halves, and the joint slab-handle predicate are also retained literally.

The original nonempty geometric witnesses are not discarded. For any actual z in the selected closed band, the field at that same z is proved nonzero. Neither the author result nor this review claims that every arbitrary regular band is nonempty; this does not weaken its conditional full-band field conclusion.

## Scope of acceptance

No actual error was found in the claimed producer. The result supplies a compactly supported normalized native field tangent to the ends. It does not supply a boundary-preserving flow, prove completeness, or construct a regular-slab homeomorphism. Those are later consumers and remain separate work. The compatible puncture smoothing is still an explicit genuine input. The original topological four-dimensional Poincare formalization remains incomplete. Root owns acceptance and integration; this review changes no author or canonical source.

## Independent native evidence

Official Lean **4.35.0**, arm64 Darwin, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, rebuilt all five exact frozen target bodies with explicit `-o` into this review's own `objects/` prefix. The two unchanged reference prerequisites `InteriorCoordinates` and `DirectionalField` were also rebuilt because neither had a native object in any accepted input prefix. All seven whole-source compiler logs are empty: zero errors, warnings, or other diagnostics. No author target object or development prefix was available as a fallback. The loader and axiom audit commands execute without emitting their own object modules; their logs contain the explicit evidence rows.

| Compiled owner | Every compiled declaration |
|---|---:|
| RegularSlabFields | 6 |
| ActualRegularSlabField | 7 |
| InteriorRegularSlabField | 1 |
| CompactRegularSlabField | 7 |
| ActualRegularSlabConsumer | 3 |
| DifferentialGeometry.Topology.Manifold.InteriorCoordinates | 1 |
| DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField | 1 |
| Total | 26 |

The independent native `Lean.collectAxioms` census selects by actual owner module, with `setExporting false` and no declaration-name filter. It covers all 26 declarations, including 14 internal/generated entries, of which 7 have private names, and 12 noninternal public entries. It rejects new axiom declarations, `sorryAx` or any other nonstandard axiom dependency, unsafe/partial declarations, and `implemented_by`. Only `propext`, `Classical.choice`, and `Quot.sound` occur. See `evidence/all-compiled-declarations.json`, `compiled-owner-census.json`, and the preserved `all-declarations.log`.

The actual native loader contains **6428 modules**: these seven fresh modules and **6421 reused prerequisites**. Every reused module's exact source/path/hash and physical object/path/hash match the frozen author's prerequisite provenance. All reused source/object families (including private/server/IR/ilean artifacts when present), tool/configuration files, and the named frozen author evidence files are locked in **63226 identical before/after SHA-256 entries**. `evidence/prior-loader.json` and `actual-loader.json` confirm unchanged actual selection, and each fresh module selects its own regular output object. The DifferentialGeometry namespace overlay contains symlinks only to the exact accepted old artifacts; the two fresh reference module families are regular new review outputs.

This review's mathematical dependency closure is narrower than the author's audit-command closure: 6421 of the author's 7142 old module records are needed here; the other 721 are not imported by this independent command source. No audit-only `import Lean` is added. This is a directly derived loader/source-header count, not an assumed total. See `evidence/exact-prior-input-coverage.json`; prior prerequisite proofs are reused read-only rather than re-proved in this bounded review.

`source-sha256.json` and `source-sha256.txt` give all five exact author target hashes; `reference-source-sha256.json` gives the two unchanged reference hashes. `evidence/fresh-object-artifacts.json` freezes the independent compiled artifact families and checks their loader hashes against the original successful compile records. Full commands and exit statuses are in `evidence/runs.json`; raw logs are preserved. No canonical, vendor, author, toolchain, dependency, or earlier worker file was modified. Model: gpt-6.1-sol; reasoning effort: max.
