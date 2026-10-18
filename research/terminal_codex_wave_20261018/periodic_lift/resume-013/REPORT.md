# Independent review: actual native comparison family and compact suspension

**Bounded verdict: PASS, pending root acceptance.** I found no mathematical or source-level defect in the frozen ten mathematical sources and two auditors in `proper_joint_handles/resume-008`. The batch constructs the actual normalized spatial family and an actual compact suspension for the unchanged comparison on the original capped cylinder. The isolated-band and original two-end regularity hypotheses remain conditional. It does not construct the product-model flow or endpoint homeomorphism, eliminate shared critical values, or prove a critical crossing or the original Poincare theorem.

This is a nonauthor review by `gpt-6.1-sol`, reasoning effort `max`. The author identifies its run as `gpt-6-astra`, effort `ultra`. I authored none of these targets and identified no authored proof prerequisite in the selected proper-handle closure. My earlier E–K proof work is not imported here. Existing reports are acceptance/provenance evidence; the mathematical inspection below is my own reading of the actual source bodies. Mechanical gate reuse is disclosed separately.

## Exact freeze and source inventory

The reviewed directory is `research/terminal_codex_wave_20261018/proper_joint_handles/resume-008/`. I read its complete `HANDOFF.md`, `SIGNATURE_AND_PRODUCERS.md`, `GAP.md`, `SPEC.md`, all twelve whole Lean sources, author verification, final manifest, and gate. The final author manifest was available and all entries matched before compilation and at handoff.

- `final-freeze.json`: `3b1f58af3a49679f8daf0d865583d103991eb3fe6dfcf14c2c11edc6dd927739`.
- Final `HANDOFF.md`: `935f972983aa169ac6231999745b7be7db7c65057d029060ca6ac5482c8ed901`.
- Author `verification.json`: `44e2f5ff502219b0ff275dbf965b0fdbaf1b435d5cc86f94baf0f43bb6e36629`.
- Author source-hash manifest: `fe26d20c1fa45d0c241ede2ad6fc4e6cb1ea0a06aab643a455ac92430829e835`.

| Complete source, in fresh build order | Lines | Actual owned declarations |
|---|---:|---:|
| NativeInteriorFamilyFields | 134 | 2 |
| NativeConstrainedFieldGluing | 172 | 1 |
| NativeEndFamilyFields | 79 | 3 |
| CappedComparisonLocalFields | 119 | 5 |
| CappedComparisonFamilyField | 118 | 25 |
| NativeCompactCutoffs | 80 | 8 |
| NativeComparisonRates | 84 | 4 |
| NativeSuspensionFields | 52 | 2 |
| CappedComparisonSuspension | 181 | 42 |
| ActualNativeComparisonSuspensions | 135 | 5 |
| NativeComparisonAxiomAudit | 27 | 0 |
| NativeComparisonAuditCheck | 16 | 0 |
| **Total** | **1197** | **97** |

The ten mathematical files have 1154 lines. `SOURCE_FREEZE.json` and `source-sha256.json` give every exact target source identity; `fresh-object-identities.json` gives all twelve independently compiled object identities. All twelve are byte-identical to their certified author objects after actual compilation, not copying.

## Actual model, family, and retained witnesses

`nativeModel` (`CappedComparisonLocalFields.lean:20`) is the original `J = (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)` on the same `W = CappedCylinder U`. The new working manifold is literally `W × ℝ` with native model `J.prod 𝓘(ℝ,ℝ)`. `comparison_product_boundary` (`CappedComparisonSuspension.lean:23`) proves its boundary equals the union of the original bottom and top crossed with the whole real line. Only the added real factor is boundaryless. No boundaryless atlas or instance on `W` or `W × ℝ` is assumed.

I also checked the consumed earlier bodies: `NativeRoundingData`, `NativeComparisonFamily`, `CappedComparisonEnds`, `JointRoundedAttachments`, `ActualNativeRoundedAttachments`, the concrete horizontal-field producers, and the interior-coordinate/directional-field reference APIs. `semantic-reference-source-lock.json` records these reads and their exact source hashes. The earlier `fiveModel` is the original halfspace model transported through a continuous linear equivalence, not a boundaryless replacement. `roundingChart D` refines numerical radius/scale fields while retaining the original point, coordinate map, function and model.

For the actual `T : InteriorRounding U g f₀ f₁ D S a`, write `r = roundedFunction (roundingChart D) T.q`, `ε = T.q.ε`, `τ = T.q.τ`. The family is the literal frozen

```
F(x,s) = (1-s)*(r(x)-c) + s*(g(x)-c-ε),
K = {(x,s) | |F(x,s)| ≤ 2τ and 0 ≤ s ≤ 1}.
```

The old producer supplies joint native smoothness and actual compactness of this exact strip. Its native regularity is derived under the original isolated-band condition, rather than assumed as a new desired field. Its full open end collars and comparison formulas are proved outputs. Its rounded sublevel is nonempty by the image of the zero standard handle under `T.attachment` (`JointRoundedAttachments.lean:84`). No empty target or invented nonempty critical stratum is substituted.

## Independent mathematical checks

### Interior fields use a nonzero spatial direction and prove zero parameter tangent

`exists_interior_family_field` (`NativeInteriorFamilyFields.lean:40`) starts at an actual spatially regular **interior** point. It obtains a genuine partial diffeomorphism from an open subset of the original manifold to an open Euclidean target, then crosses it with the identity on the real parameter. It does not place an ambient open ball through a native boundary point.

For `q = F ∘ e.symm`, noncriticality of the actual fixed-parameter slice implies that the derivative of `y ↦ q(y,s)` is nonzero. The proof chooses an actual spatial `v` with nonzero directional derivative and passes **`(v,0)`**, not an arbitrary nonzero direction of the total function, to the native directional-field producer. The nonzero directional derivative persists on a proved open neighborhood.

The zero parameter component is then derived from the producer's coordinate formula and the exact equation `Prod.snd ∘ e = Prod.snd`. The chain rule identifies the original parameter component of the pulled-back vector with that of its chart derivative; the latter is zero because the normalized direction is a multiple of `(v,0)`. Finally `spatial_rate` proves that the full differential on `(V,0)` equals the actual spatial slice differential. Thus the output has truly zero parameter tangent and actual spatial rate `-1` on its open neighborhood.

### Original bands and full collars supply the boundary branches

`original_band_of_shifted_strip` (`CappedComparisonLocalFields.lean:24`) is the needed arithmetic implication. From `ε ≥ 0`, `ε+2τ ≤ a`, `s ∈ [0,1]`, and `|v-c+ε(1-2s)| ≤ 2τ`, it proves the **original** value `v ∈ [c-a,c+a]`. Therefore the end noncriticality hypotheses are applied to the original `f₀` or `f₁` at the actual point in their original bands.

`exists_comparison_local_fields` uses the complete original bottom/top collars from `T.product_germs`. On each collar and for every real parameter, the actual comparison is `g(x)+(-c+ε(1-2s))`; this is a spatially constant shift. The old native horizontal-field producers construct fields on open neighborhoods in the full original `W`, with rate `-1` for `g` and zero derivative of the actual cylinder height. `spatial_rate_of_shift` proves that the parameter-dependent constant does not change the spatial rate. `zero_time_lift_smoothOn` and `lift_local_shift_field` use the actual tangent-bundle product equivalence, producing the native product section `(V(x),0)` with all required smoothness and height equations.

The top branch retains the original base `U` and proves the concrete top point belongs to it. The interior branch excludes both actual ends using the original boundary equality and chooses a neighborhood inside the spatial interior, so its end-tangency obligation there is correctly vacuous. No collar field, desired rate, or boundarylessness is inserted as an extra terminal input.

### Partition of unity preserves rate, zero time component, and both ends

`glue_compact_fields_with_constraints` (`NativeConstrainedFieldGluing.lean:12`) is a native-model partition argument. It refines the actual local neighborhoods into one precompact open neighborhood of the compact `K`. The global section is the locally finite sum of weighted actual local sections. Smoothness is proved using support-subordinate extension and locally finite section sums, including where a local section has no regularity outside its own neighborhood.

The rate is exactly minus the sum of the nonnegative partition weights: it equals `-1` on `K` and lies in `[-1,0]` globally. All pointwise sums have proved finite support before applying linear maps. Each supplied linear constraint survives the sum; outside a contributing neighborhood the corresponding weight is zero, rather than a local field law being used outside its valid domain. Actual `tsupport` is contained in the compact closure of the chosen precompact neighborhood.

The concrete instantiation (`CappedComparisonFamilyField.lean:67–93`) uses the spatial slice differential composed with first projection as rate. Its two constraints are second projection on **all** `W × ℝ`, and original-height differential on the union of both ends crossed with `ℝ`. Thus zero parameter component holds everywhere after gluing, and original end tangency holds at both ends for every parameter. Projection gives the actual jointly smooth spatial family, with compact support inherited from the full section. Its horizontal lift is exactly the glued section; it is not asserted without proof. The rate `-1` proves that this spatial field is nonzero at every actual strip point.

### The differential and signs are for the literal comparison

`comparison_parameter_derivative` (`NativeComparisonRates.lean:67`) rewrites the original expression as

`r(x)-c + s*(g(x)-r(x)-ε)`

and proves `HasDerivAt` with slope **`g(x)-r(x)-ε`** at every real parameter. `parameter_rate` identifies this with the native product differential on `(0,1)`. `joint_rate` then proves the exact decomposition into the actual spatial rate plus parameter component times that slope, without changing the native atlas.

Consequently the corrected spatial vector is `(g-r-ε) • V`. Its spatial rate on the strip is `-(g-r-ε)`; the unit parameter component contributes `g-r-ε`. The cancellation sign is correct. This is an explicit derivative calculation, not a supplied level-preservation certificate.

### All cutoffs and compact support are actually constructed

`exists_native_compact_cutoff` (`NativeCompactCutoffs.lean:11`) constructs a smooth native cutoff between a compact set and an open neighborhood by a two-index subordinate partition. It proves bounds in `[0,1]`, value one on the compact set, compact `tsupport`, and support containment. It does not require a boundaryless model.

The time cutoff is literally

`temporalCutoff(s) = smoothTransition(2-s) * smoothTransition(s+1)`.

The file proves smoothness, bounds `[0,1]`, equality to one on `[0,1]`, and closed support contained in `[-1,2]`. Both factors and both endpoint inequalities are used in the support proof.

`exists_native_comparison_suspension` (`CappedComparisonSuspension.lean:72`) constructs `χ = 1` on the exact strip with support in the complement of

`Deep × [-1,2]`, where `Deep = {x | g(x) ≤ c-ε-(T.q.r²+T.q.δ)/2}`.

This is the **original `g`** deep sublevel. Its closedness and its disjointness from the strip are proved from smoothness and the old actual deep-separation theorem. The compact active set is exactly `A = Prod.fst '' tsupport χ`, not a presumed compact spatial carrier. A second actual compact cutoff `ρ` is one on `A × [-1,2]`.

The section is then defined by the literal point formula

```
Z(x,s) = (χ(x,s) • ((g(x)-r(x)-ε) • V(x,s)),
          ρ(x,s) * temporalCutoff(s)).
```

`suspension_field_smooth` proves native product-section smoothness via the genuine tangent-bundle product equivalence. `suspension_support_compact` bounds the **actual closed support** by `tsupport χ ∪ tsupport ρ`, a compact set. The proof never uses the noncompact field `(Y,1)` or pretends the real parameter direction is compact.

On the entire strip, `χ=1`, the point's spatial coordinate is in `A`, and `ρ*temporalCutoff=1`; the actual joint derivative is therefore zero by the calculation above. The time component lies in `[0,1]` globally and equals one only on `A × [0,1]`. The spatial component vanishes at every parameter outside `A` and on original `Deep × [-1,2]`. Scaling the normalized spatial field preserves both-end height tangency at every parameter.

These are field equations. They do not establish that a trajectory exists, stays in the active region, goes from parameter zero to one, or fixes Deep at an endpoint. In particular, global unit parameter speed and global-in-parameter Deep vanishing are not asserted.

### Exact original supplier and honest conditionals

`HasJointComparisonSuspensions` (`ActualNativeComparisonSuspensions.lean:28`) quantifies over the actual original joint family, selected critical point, radius, and its actual `InteriorRounding`. Its three original band-regularity conditions remain arrows **inside the conclusion property**. No unique-critical-value assumption is added to the original supplier. If another critical point has the same original value in the band, that isolated-band antecedent can fail; no simultaneous crossing follows from this property.

The terminal (`ActualNativeComparisonSuspensions.lean:40`) calls `exists_actual_joint_handles_and_native_rounded_attachments` **once**. It reuses the literal `U`, original `W`, `a,b,R,S,K`, native atlas, `g,f₀,f₁`, `ℓ,D`, controls, joint handles, regular-slab fields/dynamics/completeness/products, and rounded attachments, then appends the new suspension property. The proof does not replace `g`, select a new smoothing, or lose a prior control.

`supplier-comparison.json` records a direct source-signature comparison: after removing exactly the new conjunct, and normalizing only whitespace and theorem name, the complete original inputs and old conclusion match literally. I also read the original supplier body. The compatible puncture smoothing `c/hc` and inherited Type-0 restriction remain explicit. Previous simultaneous disjoint rounding support and nonempty rounded-handle witnesses remain available unchanged.

## Exact remaining consumer and limitation

The constructed `ComparisonSuspension U T` is the concrete input to a still-missing **product-model native integration theorem**. The earlier `CappedUniformLocalFlow` producer is on `W` with model `J`, whereas this field is on `W × ℝ` with model `J.prod ℝ`. Treating the extra evolving coordinate as a fixed external parameter, or instantiating a boundaryless complete-flow theorem at `W`, would not prove the needed result.

The next proof must supply genuine full-`W × ℝ`-open initial-point neighborhoods, uniform local curves, joint dependence, and separate-end invariance for this actual field. Native continuation/compact-support completeness and accepted flow-continuity machinery can then be consumed with their actual hypotheses. Only after real time-coordinate control, active/outside cases and the flow inverse law can one prove the two endpoint maps and obtain `{r ≤ c} ≃ₜ {g ≤ c+ε}` with the desired end and deep laws. Composition with `T.attachment`, treatment of shared critical values, and end half-handle crossings remain further obligations. Their absence is the declared bounded stopping point, not an unreported defect of this batch.

## Independent official fresh gate

The exact official compiler was Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Darwin; executable SHA256 `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`. A previously absent review object prefix was created empty. All twelve unchanged whole sources were compiled there with explicit `-o`, the same author source root, and the author's heartbeat setting. All ten mathematical logs are empty. Both auditor builds emit only expected data, with zero warnings/errors.

Prerequisites use the exact ROOT_ACCEPTED proper007 peer prefix `parametric_compactification/resume-012/objects`, proper006 peer prefix `proper_flow_review/resume-002/objects`, and their accepted earlier native chain. Their receipts, verification/final-freeze hashes and all fixed peer manifest entries were checked. Every selected old source/object/artifact identity matches that accepted chain and the author's old proof bytes. **49 old author output paths were replaced by byte-identical accepted peer paths.** No author resume003–008 object prefix, target/development fallback, or new reference rebuild is present. No additional dependency was introduced; old proofs were reused read-only, without a blanket axiom recensus.

The independent native reader imports both newly compiled auditors, sets `env.setExporting false`, and queries actual module ownership for **all twelve owners**. It directly calls native `collectAxioms` on every owned declaration and rejects own axioms, unsafe, partial, and `implemented_by` entries. The measured result is **97 mathematical declarations, 16 internal/generated and 5 private**, with all five private also internal. Both compiled auditors own **zero** declarations. The actual axiom union is exactly `{propext, Classical.choice, Quot.sound}`. The full native census and flags are in `compiled-declarations.json`, including generated structure recursors/projections and private chart instances. The exact inventory agrees with the frozen author census after this independent query.

The loader counts refer to explicit roots:

- **7196** reused accepted source/object pairs;
- **7206** modules in the mathematical-stage loader: those prerequisites plus ten fresh mathematical modules, exactly the author's reported stage;
- **7208** real recursive source headers and full independent-reader loader: also the two freshly compiled zero-declaration auditors.

Both actual loader records agree with their real import closures; all twelve target paths select this review's regular fresh objects. The two-module count difference is fully accounted for and is not a hidden dependency. Native queries emit no reviewer object or extra proof declarations. All fourteen Lean stages exited zero. Commands and full logs are preserved in `runs.json`, the twelve named logs, `PriorLoader.log`, and `IndependentAllOwned.log`.

The gate's parser/build/ownership/preservation plumbing is mechanically adapted from accepted peer and this worker's prior gates; `gate-adaptation.diff` and verification record the exact provenance. The author gate and author auditor outputs are cross-checks, not substitutes for the independent native reader or this mathematical source review.

## Preservation and final freeze

All **73,747 fixed hashes** matched before and after, covering actual selected source/object/companion families, compiler/configuration inputs, fixed accepted peer evidence, target author evidence, and preserved earlier worker outputs. All **66 captured static author files** and **525 earlier worker artifacts** are unchanged. The larger count than the author's 61,544 reflects accepted peer paths, complete companion families including `.ilean`/trace metadata, acceptance locks and previous review preservation. `preservation-scope-difference.json` records the exact sets; no unreceipted trace metadata is used as proof evidence, and no whole old declaration closure was rebuilt or re-audited.

Final source/object identities, all static review artifacts, semantic reference locks, both loader roots, native census and preservation evidence are bound by `verification.json`, `source-sha256.json`, `artifact-sha256.json`, and `FINAL_REVIEW_FREEZE.json`. Live orchestration/event/process/response streams and self-referential manifest hashes are explicitly excluded. All new writes are confined to resume-013. No author, prior worker, canonical, prerequisite, toolchain or configuration file was edited. Current `STEERING.md` was reread at handoff.

There is no discovered source defect or circular desired-transport premise to report. This is a substantive, independently checked field/suspension producer under the stated conditional geometric regularity, with retained original witnesses. Product flow, endpoint comparison, shared-critical-value elimination, complete critical crossing, and Poincare remain unproved here. Root acceptance is separate and is not claimed.
