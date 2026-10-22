# Actual continuous lifts of literal normal quotient sections

The frozen original rank-only target is proved by `rawTarget_holds`. Its inputs are the actual globally smooth map d : Complex → X, a compact source S, injectivity of the native derivative at each z in S, native interiority of d(S), and a genuine quotient section σ whose actual local normal-coordinate expressions are continuous. Its output is an actual native tangent section v over S, continuous in the true pullback tangent-bundle topology, with [v(z)] = σ(z) in every literal quotient.

No local atlas, global splitting, right inverse, tangent lift, normal frame, NormalSpace, ParacompactSpace, Boundaryless ambient, or success certificate is a raw hypothesis. The finite atlas is produced internally by the sealed C3 rank-only theorem. This packet does not import the live C3 quotient-bundle files.

## Exact API

Prepend this scope's `objects` directory and import `QuotientSectionLifting` (or `QuotientSectionLiftingConsumer` for the expanded raw consumer). Names are under `Poincare4D.ActualQuotientSectionLifting`.

- `chartPatch C S` is the relatively open original-source patch of the genuine local immersion chart C.
- `chartSplitting C z hz` is the actual inverse ambient-chart derivative at the original d(z). Its horizontal column equals the actual mfderiv of d.
- `chartQuotientCoordinates hd C z hz` is the canonical continuous-linear quotient coordinate map from the sealed root supplier, applied to this actual derivative splitting.
- `QuotientSectionContinuousInCharts d hd S σ` states continuity of σ's coordinate expression on every actual local immersion chart. It supplies no chart or lifting data; this lets the raw rank-only producer choose its own finite atlas.
- `finite_atlas_quotient_section_lift d hd S A σ hσ` constructs a lift from an actual finite C3 atlas. Its section-continuity premise is needed only on the finitely selected atlas charts. This helper takes no existing tangent lift.
- `rawTarget_holds` internally produces A using `compact_immersion_normal_atlas`, then constructs the lift from the original rank/interiority data.
- `exact_original_rank_only_section_lifting_consumer` is the fully expanded unchanged raw target.

The result is

`∃ v : ∀ z : S, TangentSpace JFour (d z), Continuous (fun z => (⟨z,v z⟩ : NativePullback d S)) ∧ ∀ z, Submodule.Quotient.mk (v z) = σ z`.

`NativePullback` uses Mathlib's actual pullback of the native total tangent bundle. It does not declare a product topology on unbundled model vectors.

## Construction

The actual C3 compact atlas provides finitely many open chart patches covering S. On each patch, the literal quotient is identified with Complex using root `canonicalNormalQuotientEquiv`; the inverse quotient formula says w is represented by the actual inverse-chart derivative applied to (0,w). Applying that inverse derivative to the local coordinate expression of σ constructs a local tangent lift.

Joint continuity of these local lifts is proved using the smooth inverse-chart tangent map on the real native total tangent bundle, then the genuine induced topology of its pullback. An explicit E4 intermediate view resolves the native fibre typeclass seam in the pointwise algebra. That view is not used to infer global continuity: the continuity argument is entirely through the actual tangent map and pullback topology.

The local lift is extended by zero only as a function. Its unweighted extension is not asserted to be globally continuous. A finite subordinate partition of unity on S weights these functions. Since S is a subtype of the complex metric space, its required normality is derived automatically; the finite atlas supplies local finiteness, so no extra paracompactness assumption is needed. A weighted local lift is continuous on its genuine patch, and is identically zero near every point outside the support. Generic fibrewise scalar and finite-sum continuity is proved through linear bundle trivializations.

The global lift is the finite sum of these weighted actual local lifts. At any z, a nonzero coefficient forces z into its genuine local patch, where the local lift has quotient class σ(z). Zero coefficients contribute zero even where an extension has junk values. The canonical quotient map is linear, so the quotient of the sum is `(sum coefficients) • σ(z) = σ(z)`. The coefficient sum equals one at every z in S. The construction also covers empty compact S.

## Suppliers and future consumer

Only sealed suppliers are imported: C3's `actual_immersion_normal_frame` raw local chart/finite compact atlas (reported host ffd9bd2b, ALL130), and the root canonical quotient CLE and normal-transition algebra (reported hosts 631c42c1 and 5fa6). SOURCE_PINS.json records the exact ten directly inspected sealed source/object pins and their actual search-path resolution. C3's currently developing quotient-bundle sources were read only for interface alignment; no live object is imported or treated as a sealed theorem.

The assigned future consumer is C4's `actual_global_normal_frame` task 40ba6c07274c79f87be3ec52e10a11a732f74cac. It combines the actual canonical quotient bundle with the global LINEAR trivialization/basis result bd8326b4, proves continuity of its basis sections in the local-coordinate predicate above, then applies this tangent lifting result. That quotient-bundle continuity bridge and global linear trivialization are not duplicated here.

This theorem lifts genuine quotient sections; it does not itself produce a global quotient basis, a global normal frame, or a prescribed boundary framing. The Whitney boundary framing obstruction and possible correction remain separate. No embedded disk, DET, cancellation, product, or original Freedman theorem completion is claimed.

## Evidence and preserved attempts

All accepted modules use the official Lean 4.35 compiler through a source-bound wrapper with exact source/configuration snapshots, logs, actual exit codes, object hashes, a time bound, and an RSS bound. The target was first successfully compiled as QuotientSectionLiftingTarget-006 before any proof-assembly module was compiled. Its earlier attempts repaired the translated-source equality and native typeclass elaboration; the intended raw hypotheses and conclusion were not weakened. TARGET_FREEZE.json preserves that pre-first-success repair history. The final target has remained unchanged since its successful freeze.

All failed attempts are preserved. ProbeNativeCoordinates is an excluded diagnostic source with no accepted compiled object; it isolated the concrete-E4 versus native-fibre elaboration seam and is not imported by the proof. No baseline or dependency library was rebuilt. VERIFICATION.json binds the current accepted sources, objects, logs, wrapper and environment, checks the exact expanded raw consumer and unchanged supplier pins, and reports the all-owned/private/generated std3/safety audit. HOST_MANIFEST.json declares the final local file set.

Final executed audit: **ALL35** across five owned mathematical modules, including 11 internal/generated names and zero private names. Only propext, Classical.choice and Quot.sound occur; owned axioms/unsafe/partial/implementedBy replacements are rejected. The exact raw consumer and all current accepted modules compile without warnings. Eighteen bounded attempts are preserved, eleven unsuccessful, including the excluded native-coordinate diagnostic. Current accepted receipts are Target006, FiberwiseContinuousSums005, LocalQuotientSectionLifts002, QuotientSectionLifting002, Consumer001 and Audit001.
