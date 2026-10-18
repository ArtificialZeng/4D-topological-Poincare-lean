# Independent review of native local dynamics on the original capped cylinder

The independent review is **PASS** for the bounded local-dynamics claim. No actual mathematical error was identified in the seven frozen sources; the complete native build, all-declaration audit, actual loader checks, and input locks also passed. I authored none of these targets. This is not root integration or a proof of the original Poincare theorem.

## Frozen target and exact domain

The seven mathematical modules are `NativeFlowUniqueness`, `NativeEndFlow`, `CappedNativeLocalFlow`, `CappedNativeInvariance`, `CappedNativeEndDependence`, `NativeSlabDynamics`, and `ActualNativeLocalDynamics`, all in the author's `proper_joint_handles/resume-004`. Their complete literal sources, SPEC, HANDOFF, GAP, source manifest, final verification, and completed exit record were read. Before this review's official gate began, the author had a completed PASS verification and handoff, and all nine manifest entries (seven mathematical modules and two author audit commands) matched their frozen hashes. The independently reviewed targets are exactly the seven mathematical owners listed by that final verification.

The local dynamics use the literal `ProperCobordism.CappedCylinder (U : Set P)`, the inherited `CappedBoundary.cappedChartedSpace U`, and the same native model `J=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)`. They do not replace W by its interior, a double, or an ambient boundaryless manifold. `TangentToEnds` is the original height-derivative equation on the union of the actual bottom and top ranges. Its `height U` is the original cylinder coordinate. The five-source native field prerequisite is the exact root-accepted resume-006 result, including its unchanged g, full closed slab, and original V properties.

## Uniqueness genuinely includes the boundary

`NativeFlowUniqueness.integralCurveAt_eventuallyEq` (line 18) assumes native C¹ smoothness and two actual local integral curves with the same initial point. It does not assume an interior point or a boundaryless manifold. The coordinate field is the actual tangent-coordinate representative. `ContDiffWithinAt.exists_lipschitzOnWith` supplies a local relative Lipschitz bound on the convex native range `range I`. Coordinate curves take values in `range I`; their continuous convergence is proved into the corresponding neighborhood-within filter. Their derivative equations are the transformed actual ODE equations. The ordinary relative-domain uniqueness theorem then applies, and the proof transfers equality back inside the actual chart source. The missing ambient ball at a boundary point is not assumed.

Open-interval uniqueness (line 69) uses connectedness plus a closed/open equality set; its Hausdorff hypothesis is present. Global uniqueness (line 107) concerns two already supplied global integral curves; it does not assert their existence. No invented `BoundarylessManifold J W` instance is introduced.

## Actual local existence and positive time

`NativeEndFlow.exists_product_end_trace` (line 18) derives a smooth end-base field w from the given native V. It pulls V through an actual product partial diffeomorphism and proves the interval component is zero from the original height-tangency equation. The proof uses injectivity of the derivative of the actual interval inclusion. It therefore respects the native top-chart orientation instead of replacing that derivative by an assumed identity. Smoothness of w follows by genuine tangent-product projection, and the derivative of the actual inclusion pushes `(w,0)` to V.

`exists_integralCurveAt_product_end` (line 84) constructs an integral curve using the existing boundaryless local ODE theorem only on the genuine Euclidean-model end base P. In the top instantiation that base is the original open U, with its inherited Euclidean-model structure. The explicit `BoundarylessManifold.isInteriorPoint` call is on this end base, never on W. The resulting curve is pushed through the actual product chart and its native derivative equation is proved by the chain rule and the trace identity.

`CappedNativeLocalFlow.exists_bottom_integralCurveAt` (line 32) and `exists_top_integralCurveAt` (line 63) instantiate these constructions with the original bottom P and top U. The bottom slice belongs to the actual capped-open source for every p. The top chart's entire U×I source belongs there because its base is in the original U. The resulting curves start at the specified original end point. Their values stay on that original end for all real arguments; only their local time neighborhood is asserted to solve the ODE.

`exists_capped_integralCurveAt` (line 102) constructs a curve through **every specified z:W**. It handles the bottom and top first. If neither membership holds, `CappedBoundary.boundary_eq_ends` proves z is a genuine native interior point, where the existing interior local-existence theorem applies. No point of W or original end is discarded.

This conclusion has a genuine nonempty time interval. Mathlib's `IsMIntegralCurveAt` is the actual derivative equation eventually on `𝓝 0`, not an isolated derivative at zero. The checked `isMIntegralCurveAt_iff'` in `IntegralCurve/Basic.lean` gives a radius ε>0 with the integral-curve equation on `Metric.ball 0 ε`, equivalently `Ioo (-ε) ε`. It cannot be satisfied by a zero-length or empty time interval. This interpretation needs no new assumption or test theorem.

## Preservation, support, and the exact dependence claim

`CappedNativeInvariance` derives local preservation for any native solution by comparing it to a constructed end curve through the same point. It proves each actual end is closed by identifying it with original interval height 0 or 1. Connectedness of the solution's open time interval and the local uniqueness argument then give the two separate membership equivalences in `capped_integralCurveOn_end_iff` (line 81). The actual boundary identity gives the native interior-membership equivalence in `capped_integralCurveOn_interior_iff` (line 113). The assertions concern geometric ends and times inside one connected open solution interval; they do not extend a solution to its time-domain endpoints.

`NativeFlowUniqueness.integralCurveOn_Ioo_eq_of_not_mem_tsupport` (line 123) proves stationarity outside the **original** closed `tsupport V`: there V=0, so comparison with the constant integral curve gives equality throughout the given connected interval. `integralCurveOn_Ioo_tsupport_iff` (line 136) gives support-membership equivalence at any two times in that interval. For the actual supplied V this support is compact. These statements trap existing trajectories; they do not prove that such trajectories extend for all time.

`NativeEndFlow.exists_joint_integralCurves_product_end` (line 121) applies the existing jointly smooth local-flow theorem only to the derived smooth field w on the genuine end base. The obtained T is strictly positive; the parameter neighborhood is open in that base. Pushing the family through the actual product inclusion proves both native joint smoothness and the V equation on the stated product neighborhood.

`CappedNativeEndDependence.exists_bottom_joint_integralCurves` (line 19) and `exists_top_joint_integralCurves` (line 60) instantiate this exactly. Their initial neighborhoods are respectively open in **P** and **U**, and their joint domains are `Ioo (-T) T ×ˢ O`. Their values lie in the original corresponding end. Their arbitrary values outside the stated O/time neighborhood are not claimed to solve the ODE or have joint smoothness there. These theorems supply no initial neighborhood open in full W around a boundary point, and no dependence on nearby interior initial points is claimed.

## Same field, unchanged consumer, and genuine inputs

`NativeSlabDynamics.has_native_local_dynamics` (line 49) proves its entire predicate from the original native smoothness and end tangency. The existence, uniqueness, invariance, support, and end-dependence properties are conclusions. The generic uniqueness lemmas naturally accept existing curves to compare; that is not a solution-existence assumption in the constructor.

`HasNativeRegularSlabDynamics` (line 66) uses **one existential V** for all the old field properties and all the new local dynamics. Its bridge `has_native_regular_slab_dynamics` (line 78) destructures the accepted field witness, retains precisely that V and every existing proof, and appends `has_native_local_dynamics`. Smoothness, compact support, dg(V)=-1 on the entire unchanged closed g-band, global rate [-1,0], original height tangency at both ends, and pointwise nonvanishing on that band are all retained. This does not choose a single field shared by all different bands or construct a coherent global flow.

The final constructor `exists_actual_joint_handles_and_native_local_dynamics` in `ActualNativeLocalDynamics.lean:18` invokes the root-accepted actual field supplier once. A literal whitespace-normalized signature comparison passes after deleting only the appended `HasAllNativeRegularSlabDynamics` conjunct inside the original hc let-instance. The returned witnesses and existing proof tuple are reused directly. The original nonempty U, cap homeomorphism/embedding/patch, W, a/b/R/S, K, g/f₀/f₁, ℓ/D, properness, all five StepControl conditions at both exhaustions, Morse/end formulas, native handles, attaching data, and joint separation are retained. `semantic-preservation.json` records the comparison and same-V checks.

The final constructor assumes no integral curve, supplied native flow, extension certificate, completeness, or slab product. Its field comes from the already proved producer under the same genuine three-stratum noncriticality conditions for each requested regular closed band. Compatible puncture smoothing c/hc remains an explicit genuine input. It is not constructed here, and no source-topology or embedding certificate is silently strengthened.

Nonvacuity is preserved: original cap nonempty witnesses remain in the conclusion, and local existence starts at any specified original z:W. For a supplied original slab point, its same normalized nonzero V is retained. No nonemptiness of every arbitrary regular band is newly claimed.

## Acceptance boundary

No actual error was found in the claimed bounded local node. Uniform local time and joint dependence for initial points in a full W-neighborhood of a boundary point, native compact-support completeness, a global native flow, and the whole regular-slab homeomorphism remain unproved in these sources. The author explicitly records those limitations in HANDOFF, GAP, and verification. The existing reference full-neighborhood local-flow theorem has an actual `[I.Boundaryless]` assumption and is used here only on the end base. Its boundaryless pipeline cannot be counted as a proved native-W completeness theorem. These limits are not defects in the narrower producer it actually claims.

The original four-dimensional Poincare formalization remains incomplete. This review makes no root integration or canonical acceptance claim and leaves the next direction to root.

## Native verification

The official native Lean **4.35.0** binary (arm64 Darwin, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) freshly compiled every whole mathematical target from an absent output object into the new independent `resume-007/objects` prefix, with explicit `-o`. All seven mathematical compiler logs are empty: zero errors, warnings, or other diagnostics. No reference source needed rebuilding: every actual dependency had an accepted native object, including the two reference modules rebuilt and accepted in resume-006. Neither the current author's development/fresh target directories nor its old field prefix were available as target fallback.

The root-accepted independent resume-006 overlay supplied the exact five field modules and its two unchanged reference modules. Their source hashes and compiled bytes match both that accepted independent receipt and the author's frozen prerequisite receipt. The other 6421 old modules match the accepted resume-006 cache receipt as well. The full reused prerequisite count is **6428**. An additional whole-artifact crosscheck verified **63177** distinct reused source/artifact paths against prior hash receipts, plus **33** configurations against the root-accepted input lock. This includes private/server/IR/ilean artifacts where present, rather than checking only each main olean file. See `evidence/prior-lock-crosscheck.json`.

| Fresh mathematical owner | All compiled declarations |
|---|---:|
| NativeFlowUniqueness | 5 |
| NativeEndFlow | 3 |
| CappedNativeLocalFlow | 8 |
| CappedNativeInvariance | 6 |
| CappedNativeEndDependence | 3 |
| NativeSlabDynamics | 13 |
| ActualNativeLocalDynamics | 1 |
| Total | 39 |

The independent native census uses `setExporting false`, selects every constant by its actual module owner, and applies `Lean.collectAxioms` with no declaration-name filtering. All **39** declarations passed, including **17 internal/generated entries**, of which **8 have private names**, and **22 noninternal public entries**. Only `propext`, `Classical.choice`, and `Quot.sound` occur. New axiomatic declarations, `sorryAx`/other nonstandard axiom dependencies, unsafe or partial declarations, and `implemented_by` are rejected. The exact owner/name/visibility flags/axiom sets also match the author's census. The auxiliary loader and audit commands execute without emitting object modules.

The actual native loader and recursively resolved source headers agree on **6435 modules**: seven fresh targets and 6428 reused prerequisites. Every fresh target selects its own regular output object, whose hash matches the successful compilation record. The exact previous physical paths/hashes remain selected for reused objects, apart from namespace-overlay symlinks to those same accepted physical artifacts. Source, object-family, tool, configuration, and frozen evidence locks contain **63254 identical before/after SHA-256 entries**. The author's frozen old receipt contains 7149 modules; 721 audit-only old imports are not needed by this independent mathematical closure. This count was derived from real headers and the native loader, without adding an audit-only `import Lean`.

`verification.json` combines this gate with the semantic assessment. Exact seven-source hashes are in `source-sha256.json` and `source-sha256.txt`. `evidence/runs.json` records all commands, statuses, and timings; all raw compiler/loader/audit logs are preserved. `all-compiled-declarations.json` and `compiled-owner-census.json` preserve every declaration row; `fresh-object-artifacts.json` freezes the fresh output families; `cache-provenance.json`, `prior-loader.json`, and `actual-loader.json` preserve exact input coverage and selection. No failed build attempt occurred in this review. No unchanged library was rebuilt. All author, canonical, vendor, earlier worker, toolchain, and dependency files remained read-only. Model: gpt-6.1-sol; reasoning effort: max.
