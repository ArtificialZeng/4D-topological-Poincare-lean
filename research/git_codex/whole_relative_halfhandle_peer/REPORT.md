# Scoped independent semantic review: actual smooth retained whole halfhandle

Verdict: **PASS for the stated whole-map / native-chart / exact-retained-intersection combination.** No missing mathematical premise or circularity was found in the inspected proof bodies. This is an independent source-level review, not a fresh compilation, not human-expert approval, and not acceptance of handle exchange, global component control, Whitney/DET, a proper product, or the original Poincaré theorem.

The reviewer did not modify any mathematical source, Git/index, Engine state, author worktree outside this report directory, or existing build evidence. No CLI model was launched and no library was rebuilt.

## Frozen targets and validation boundary

| Target | Fixed proof commit | Source/author evidence inspected |
|---|---|---|
| Whole retained intersection, eight new mathematical sources | `1e2f15027f20be9f58e4d741d8b9a58dee400b8f` | `actual_whole_retained_halfhandle/REVIEW_GUIDE.md`, all eight proof bodies, terminal `ActualWholeRetainedHalfhandle-002.json`, `Audit-001.log`: 148 owned declarations, standard three axioms |
| Whole native extension, two new mathematical sources | `3e9f3f8abcdfb592903d83ff8e147bb9bc91976d` | `WholeNativeRawCompatibility.lean`, `ActualWholeHalfhandleNativeExtension.lean`, primary `-002.json`, `Audit-001.log`: 20 owned declarations |
| Shared inward-clock restriction | `53bdb40594b9b6ab93a969f5c9e7a9fea655cb7b` | Entire `WholeHalfhandleClockRestriction.lean`; existing `ClockAudit-001.log`: 25 owned declarations |
| Same-map smooth/retained combination | `9af54fc78cba59e5dd43809fdce9374e4f26967b` | Entire `ActualSmoothRetainedHalfhandle.lean`, source SHA-256 `47cfee97ebf5c85673dff902aa773e9b8095914157b0815adabdce3e9543e9cd`; primary `-002.json` exit 0, empty log; `Audit-001.log`: 44 owned declarations |

Author compilation uses the pinned official Lean 4.35.0 executable. The inspected terminal receipts identify stable source hashes and successful compilations; the inspected audit drivers reject owned axioms, unsafe/partial declarations, `implementedBy`, and nonstandard transitive axioms, and print the terminal theorem telescopes and `#print axioms`. The permitted axiom set is `propext`, `Classical.choice`, `Quot.sound`. These are author validation records, not an independently rerun kernel gate. A fresh grouped milestone gate, if required, remains the integrator's separate action.

Other fixed direct sources inspected only where consumed: CP1/2 `49d2e40615969f2a4ab8315c9ee5105b34e88cfb` (whole base, whole parameters, original actual map and laws); DeepSeek DS138 `291aee418e3708e6b60916f1d11115a22b1fa8ce` (actual compact-middle avoidance); original endpoint level/anchor lemmas; native raw end-chart coordinate/source formulas; native arc-product composition; and the whole plane partial-diffeomorphism proof at `c5d2d19cc5dad38113918d40feb03f816c28cca7`. This was a bounded dependency check, not a whole-project census.

## Exact accepted mathematical scope

In namespace `Poincare4D.ActualSmoothRetainedHalfhandle`, the two principal declarations are:

- `exists_original_bottom_smooth_retained_halfhandle`;
- `exists_original_top_smooth_retained_halfhandle`.

Their common original input telescope is `P : Type` with topology, `Euclidean4` charted space, a compatible `C∞` manifold structure and `T2Space`; `U : Opens P`; the **same** `R : OriginalRealization U`; and an original regular-stage index `m : ℕ`. The bottom input is an original regular arc tube `T` in a physical domain `D : Set P`, an actual `C : CollaredNeatTube T R.bottom_function (R.inputs.level m) {x | bottom x ∈ retainedSet R m}`, its saved `H : RetainedHalfspaceChart C R.function bottom`, and the signed actual endpoint derivatives `deriv (R.bottom_function ∘ T.center) 0 < 0` and `0 < deriv (R.bottom_function ∘ T.center) 1`. At the top, the physical tube, domain and `H.chart` are genuinely `U`-valued, with `R.top_function` and `top` replacing the bottom data. No additional desired whole map, whole retention certificate, inverse, smooth extension, middle-height inequality, or new chosen collar is a terminal input.

The output is a nonempty `BottomSmoothRetainedHalfhandle` / `TopSmoothRetainedHalfhandle`. It contains one actual calibrated whole map

`E : ([0,1] × closedBall (0 : Fin 3 → ℝ) r) × unitInterval → CappedCylinder U`,

with strictly positive `r`, inherited closed embedding and original-map laws; and a genuine native `PartialDiffeomorph arcEndModel endModel ArcEndParameters (CappedCylinder U) ∞`. For **every** closed-domain `q`, the actual point `(((q.time : ℝ), q.normal), halfClock q.inward)` lies in that chart's true source, the chart equals this very `E q`, and

`E q ∈ retainedSet R m ↔ (q.time : ℝ) = 0 ∨ (q.time : ℝ) = 1`.

The normal fibre is unchanged `Fin 3 → ℝ` with the existing sup norm. This is a closed cubical normal disk, not a newly introduced Euclidean round sphere. The ambient model is the existing product with native one-dimensional half-space; the code does not replace W with a hypothetical product or claim an everywhere-smooth inverse of a clamp.

The `C`, `H` and derivative assumptions remain explicit local original-data hypotheses. This review does not independently prove all global finite-family producers or generalize `P : Type` to arbitrary universes. Nothing in the new signatures disguises an unproved exchange or DET premise.

## Interface audit

| Interface / risk | Verdict | Source-level reason |
|---|---|---|
| Entire two attached feet really lie in the retained set | PASS | `whole_level_foot_mem_retained` forms the continuous image of the entire closed normal disk times the inward interval, proves it lies in the raw superlevel, supplies the actual old retained anchor, and applies preconnected-component saturation. `bottom_attached_foot_mem_retained` and its top analogue obtain that anchor from `original_chart_foot_anchor C H`, not height equality alone. |
| Exact exclusion near both feet | PASS | `exists_retained_halfhandle_scalar_control` constructs a positive endpoint width and normal bound from the signed actual derivatives and the same scalar's axis identity, continuity and strict monotonicity. The endpoint readout is invoked only after proving the retimed scalar lies inside `C.width`, with the full closed normal bound justified by `F.base.radius_lt_width`. Strict decrease from 0 or strict increase toward 1 gives an actual height below the level at every non-endpoint in those windows. |
| Middle exclusion, including positive deleted islands | PASS | `exists_bottom_middle_scale` / top use DS138 on **the same** `R,m,T,F.base.tube,F.collar`. DS138 uses the proved actual identity `retainedSet R m = (interior filledHull)ᶜ` to get an open complement, actual `NeatTube.interior_outside` at time zero, and compact uniform time. It does not infer retained exclusion from a sign of g. |
| Retimed middle strip | PASS | The same saved scalar is compared monotonically at `δ` and `1−δ`, yielding `[δ/2,1−δ/2]` for all middle parameters and the chosen small positive normal interval. The DS138 strip is exactly this larger compact strip. |
| Physical versus normalized clocks | PASS | `InwardScaleChoice` controls `Q.width * τ` and the actual normalized clock `(Q.width / collar.width) * τs`. `unscaleTime` and `scaledTime_unscaleTime` give an exact representation in the DS138 clock. The proof does not identify scalar ν with the native unit-interval label. |
| Exhaustive exact retained intersection | PASS | `exists_*_retained_normal_scale` splits all t in the unit interval into t=0, t=1, initial endpoint window, terminal endpoint window, and middle. Both inclusions are proved. There is no omitted seam or lateral-normal case: the normal label is quantified over the entire closed ball in every branch. |
| Same actual whole map after the first shrink | PASS | `exists_*_retained_halfhandle_of_whole` returns `B.original = F`. `shrinkBottom` / `shrinkTop` retain literal base and compact collar; `shrinkParameters` precomposes the old map by s↦σs, preserving the old scalar and transverse label. This is not a newly selected existential packet. |
| Native C∞ extension for any saved F | PASS | The extension theorem takes arbitrary existing F. It constructs the whole plane diffeomorphism for `F.parameters.scalar` from genuine smoothness and exact axis identity, shrinks the inward width into its open source rectangle, uses the actual normal-preserving arc lift, then the same physical `H.chart`, then the original native end chart. Source membership is proved at all three composition stages for every q. |
| Old C0 collar versus new native chart | PASS | `nativeChart_restriction` proves equality by the literal original-W base and time coordinates. It does not assert equality of independently chosen collars. The raw chart is at twice the actual shrunk width and is evaluated at `halfClock s`, so its time equals the actual saved map time. Original NB/NT membership then proves membership in the target-restricted chart source. |
| Two successive shrinks and combined witness | PASS | The first retained packet is fed directly to `extension_after_shrink`. `retained_iff_after_shrink` transports the exact old retained law because the shrink leaves t and the transverse label fixed. The final record stores that very twice-restricted packet. The equality/HEq outputs for base, dependent collar and scalar are all reflexive; HEq handles the dependent collar type rather than changing the geometric object. |
| Actual top space and orientation | PASS | The top physical chart/product is over `U × unitInterval`, and its raw chart sends the time to `1−2width*s`; no arbitrary point of P is smuggled into U. The actual height law at both ends is the existing plus-inward-height law. |
| Roof, lateral faces and all corners | PASS for source coverage only | `whole_source` quantifies over the entire closed domain: t=0/1, ‖v‖=r and inward s=0/1 are included. At the roof the native source clock is 1/2, strictly less than the raw chart endpoint 1. This proves coverage and equality there, not a corner-rounding theorem or the complete trace boundary decomposition. |

## Why the main predicates are not merely assumed

The intermediate records legitimately store properties, but the terminal original-data producers construct those records. The whole retained property is discharged by the endpoint/middle argument above, and the native chart is discharged by actual partial-diffeomorphism composition. The combination theorem consumes the two proved producers on the same saved packet. There is no mutually recursive reliance between retained membership and native smoothness; the shared `WholeHalfhandleClockRestriction` is the only synchronization layer. The whole-map producer depends on earlier scalar and collar producers, not on the new retained or native-extension results.

The fixed original-data hypotheses are meaningful conditional local geometry. In particular the two endpoint signed derivatives are compatible with a tube that leaves the retained region between equal-level feet; this review found no incompatible `5 ≤ 4`-style hidden codimension premise or impossible normalization condition. It does not claim a new standalone model witness or regenerate the earlier original-data production theorem.

## Remaining obligations and integration recommendation

This is an appropriate scoped combination milestone after the integrator's one grouped kernel/axiom gate. Preserve the fixed commits and distinguish source-level peer PASS from that gate. No author or reference dependency needs a routine rebuild to continue development.

Freedman printed pp.440–441, source text lines 3471–3497, calls for back-and-forth index-one handle-pair exchanges of dimension (5,4), followed by a **global** π₀ statement. This packet supplies actual smooth whole halfhandles with exact attaching-foot intersection. It does **not** yet supply the literal attachment/trace equivalence, simultaneous finite-family separation, full face/corner identification and rounding, modified-tail/proper back-and-forth construction, global component-injection theorem, 2/3 geometric cancellation, Whitney move, DET, Casson standardness, proper product, or original Poincaré theorem. Those remain separate consumers; a connection of one selected p/q is not the global component result.

Human-expert confirmation of the original theorem's full semantics: **not performed**. Final theorem completed/submitted: **false**.
