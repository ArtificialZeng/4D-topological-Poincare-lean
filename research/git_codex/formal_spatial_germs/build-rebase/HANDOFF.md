# Public actual commuting-base rebase

Stable namespace `LashofFormalRebase` in `RebaseRepresentative.lean`. For actual microbundles ξ over M and η over Q, continuous q:A→M, q′:B→M, j:B→A with q∘j=q′, and an actual representative F over f:A→Q, `rebaseRepresentative ξ η q q′ j hj f F` has source microbundle `pullback ξ q′`, ORIGINAL target η and base map f∘j. No injectivity of j and no desired extension are assumed.

`rebasePoint` retains the original physical fibre and changes only its base tag. Public value and section formulas are exact. `rebaseRepresentative_source` is the literal inverse-image source; `rebaseRepresentative_apply` holds as a total-function formula, with mathematical continuity/injectivity certified only on that actual source. Identity and two-stage composition preserve BOTH exact source sets and total values. Dependent base-map-indexed representative objects are never forced equal merely to compare their values.

The construction follows the canonical PRIVATE `HornSpatial.rebasePoint/rebaseRepresentative` proof pattern, now with public formulas needed by parameter/spatial germ operations. Existing public `BundleMapRepresentative.pullback` changes the target to a pullback and requires further composition/canonical source transport; it is not a one-line drop-in retaining this exact source/value API. No existing canonical file was edited or privately named declaration imported.

Normal author official Lean4.35 source compile `run-02` EXIT0, zero diagnostics. The public query prints all13 declared API constants; all depend on std3 or fewer. The first local attempt failed only in simp elaboration of identity proof arguments and is retained. Exact command and LEAN_PATH are in run-02.json/environment.json. Ready object prefix: this build directory's `objects`; readonly prerequisite union: `union`. No reference sources were rebuilt or audited, no full all-owned gate, no Git/shared-cache mutation.

This is a necessary public data-rebase helper; not new geometry, a formal spatial quotient, formal Kan fibration, horizontal homotopy equivalence, B or S2. Source is stopped for downstream consumption. Root owns subsequent quotient construction.
