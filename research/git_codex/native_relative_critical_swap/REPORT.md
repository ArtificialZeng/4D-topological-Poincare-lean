# Original native relative gradient strip — CP1

Contributor: **Codex**, not external Claude. Actual official Lean4.35 compiles seven mathematical sources and owned Audit with zero warnings. All **71 owned declarations**, including generated/private records, use at most `propext`, `Classical.choice`, `Quot.sound`; owned axioms/unsafe/partial/implementedBy substitutions are rejected. Exact bytes and successful receipts are in verification.json.

## Real mathematical result

Entry module `ActualNativeGradientDynamics`, namespace `Poincare4D.NativeRelativeCriticalSwap`, terminal `exists_original_smooth_native_gradient_dynamics`.

Inputs are complete ORIGINAL `OriginalMorseData U g f0 f1`, a<b, true original native endpoint regularity at a/b, and regularity of both entire end functions f0/f1 throughout [a,b]. No original chart, desired vector field, desired flow, general-position certificate, native Boundaryless instance or desired swap is an input.

Outputs internally construct all original native critical points in the band as a finite set; actual five-coordinate `GradientLikeStrip fiveModel g a b crit`; original true chart-ball interiors; a transported native field tangent to both physical ends; and its all-time complete native flow, with initial condition, integral-curve equation, group law, global joint C∞ dependence, exact physical-end/support preservation and support-exterior stationarity. The gradient strip is the genuine reference structure: compact support, global rates [-1,0], unit rate outside true small critical balls, strict negative rate at every noncritical band point, disjoint actual original normal charts, and the exact local `ModelField.modelField` pullback formula are all proved fields.

`original_native_five_index_eq` proves the model's grading is the actual original native Morse index using Hessian naturality at genuine original interior critical points. The five-coordinate manifold is just a continuous-linear model reindexing of the same physical half-space W. It is not declared boundaryless.

## Construction and provenance

1. `NativeRegularBackground`: actual original end/interior local right inverses, constrained partition, sigma compactness derived from original compact sublevels, and zero-time restriction produce an actual compact native field on any true compact regular subset. Global rate bounds and physical-end tangency are proved.
2. `NativeNormalCharts`: given real handle normal charts are adapted with the SAME chart map; alternatively original Morse data generate the true index normal chart in a prescribed original open neighborhood. Local interior Morse coordinates are used; whole W remains a manifold with boundary.
3. `ActualChartBackground`: internally select all actual critical points in the compact original band, pairwise disjoint original open neighborhoods and real normal charts; prove the complement of original small chart balls compact and noncritical; produce its actual background. No caller-supplied finite chart family/field is accepted.
4. `NativeFieldModelTransport`: genuine derivative/tangent-map model reindexings prove field C∞, compact support, rate preservation and native inverse transport. These are actual derivatives of the identity model-change diffeomorphism.
5. `NativeRelativeGradientStrip`: reuse the reference convex model-gluing proof AFTER replacing its unavailable boundaryless background-existence step by the new actual native producer. Every reference GradientLikeStrip field is proved. Model contributions vanish on the actual physical boundary because all original chart balls are proved interior. This proves actual native tangency and complete native dynamics.
6. `NativeBackgroundFlow` and `ActualNativeGradientDynamics`: consume existing actual native compact-support ODE completeness/smooth-dependence theorems at the newly constructed same field. No assumed flow is smuggled in.

The reference ModelField had two real Lean4.35 `contDiff_apply` API mismatches. An isolated, provenance-bound reference copy changes only those two codomain-family arguments. The original library files are untouched. CriticalFinite and GradientLike are unchanged sources compiled into own cache. Their code is not credited as new mathematics. See reference_compat/PROVENANCE.md and exact patch.

## Exact remaining wall

This proves the INITIAL gradient-like compact-field/complete-flow producer required by the critical-swap route. It does **not** prove relative general position, a trajectory-invariant cutoff separating the critical p/q tubes, a large monotone rearrangement crossing g(p), or the full native relative swap.

Reference `Swap.lean:165` next calls `GradientLikeStrip.exists_gradientLike_generalPosition`. The reference flow accessors and GP/trajectory-cutoff proofs still require Boundaryless and cannot be invoked at fiveModel. Next actual work must use the newly OUTPUT native complete flow (and the real model-change derivative identities) in place of that old Boundaryless flow. General-position perturbations are in actual interior normal charts and must retain end tangency; then reconstruct a genuine cutoff and large rearrangement. Arbitrarily small value shifts are not a substitute.

This checkpoint does not prove global index ordering, Whitney/DET, geometric handle cancellation, proper h-cobordism product, or the original topological Poincare theorem. It also does not assert boundary-regular windows exist around every arbitrary pair.
