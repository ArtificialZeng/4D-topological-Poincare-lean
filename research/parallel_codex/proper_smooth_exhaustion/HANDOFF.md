# Global smooth proper exhaustion on the actual capped cobordism

## Claim and precise scope

Two sources, three public theorems. No other source, configuration, or old object was modified. All statements allow manifold boundary/corners. Compatible smoothing of the original puncture remains an explicit input; no smoothing-existence theorem is claimed. The function is not asserted Morse, and no sublevel is asserted regular or a smooth barrier.

Namespace: `Poincare4D.ProperSmoothExhaustion`.

- `SmoothProperExhaustion.exists_smooth_proper_for_exhaustion` is the file/module; the declaration itself is `Poincare4D.ProperSmoothExhaustion.exists_smooth_proper_for_exhaustion I K`.
- `exists_nonnegative_smooth_proper I` removes the need to supply a compact exhaustion.
- `exists_actual_capped_smooth_exhaustion h p c hc` supplies the literal actual cobordism and its two complete smooth proper end restrictions.

## Generic proof and existing-library reuse

The first file imports only three Mathlib modules. The search found native `exists_contMDiffMap_forall_mem_convex_of_local_const` in `Mathlib/Geometry/Manifold/PartitionOfUnity.lean:656`, rather than a ready-made global proper-function existence declaration in the inspected topology/manifold/exhaustion interfaces. No priority or comprehensive novelty claim is made.

For any prescribed `K : CompactExhaustion M`, the native `K.find` is the least integer layer containing each point. `K.exists_mem_nhds` makes `(K.find : M → ℕ)` locally bounded above. On the family of real convex sets `t x = Ici ((K.find x : ℕ) : ℝ)`, the existing smooth local-constant-selection theorem gives one globally smooth `f` with `K.find x ≤ f x`.

This is the full global function, not a sequence of unrelated compact barriers. It gives nonnegativity and the exact containment `{x | f x ≤ (n : ℝ)} ⊆ K n`. Every real sublevel is closed and contained in a sufficiently large compact `K n`. Preimages of arbitrary compact target sets are closed subsets of such compact sublevels, giving the native `IsProperMap f`. Every compact source subset has a bounded continuous image, hence lies in an integral sublevel. The statement thus gives cofinal control for ANY supplied compact exhaustion.

The second generic theorem constructs `CompactExhaustion.choice M`. Local compactness is derived from the finite-dimensional model via `I.locallyCompactSpace` and the actual charted-space theorem; it is not an extra hidden assumption. T2 and sigma compactness are explicit. No nonempty or boundaryless assumption is present. The empty-manifold and compact-manifold cases are included.

## Actual W and end restrictions

The second file calls `exists_actual_both_strong_deformations h p` exactly once. This constructs one open `U` in the original puncture `P`, an actual closed embedded D4 whose interior is U, and the two proper end inclusions. The same U is retained throughout; there is no second call to an older existential actual-W/controlled-ends package.

The explicitly supplied `c` is a `ChartedSpace Euclidean4 P` on the SAME original puncture topology, with `hc : IsManifold (𝓘(ℝ,Euclidean4)) ∞ P`. The cap atlas is the inherited open-subspace atlas from c. The actual `W = CappedCylinder U` uses `CappedBoundary.cappedChartedSpace U`, the open-subspace atlas of `P × unitInterval`; `CappedBoundary.isManifold_capped` proves its genuine smooth-with-boundary structure. It is never equipped with a fictitious boundaryless atlas.

Original h implies second countability; finite-dimensional charts and openness supply local compactness, hence sigma compactness of W. The generic theorem constructs `f` on that same W. The two exact maps into W are smooth because, after the genuine open-subtype criterion, they are literally `x ↦ (x,0)` and `u ↦ (u.val,1)`. The top inclusion uses the actual open-subspace atlas on U. Their properness is taken from the proved SAME-U geometric construction, not added as an assumption. Composition gives `IsProperMap (f ∘ bottom U)` and `IsProperMap (f ∘ top U)`. All real sublevels in W and their two entire end preimages are compact.

## Verification and provenance

See `source-freeze.json`, `evidence/verification.json`, and `verify.py`. The author gate rebuilds both frozen sources from an empty new object directory, then queries every public declaration. The two preliminary development objects are excluded from the final path, with fallback detection. All recursive import source headers (including implicit Init), the actual reused object files, project/package configurations, and accepted independent prerequisite evidence are hashed before and after. Existing canonical/reference/package dependencies are reused, NOT rebuilt or re-certified. Research dependencies come only from the listed accepted independent review object directories and are checked against their source hashes and successful independent runs.

This is an AUTHOR integration gate, not an independent review of these two new sources. No current A7/B8 file is imported, read, or used. The precise terminal result is a global nonnegative smooth proper exhaustion with proper smooth end restrictions. Regular values/frontiers, Morse perturbation, handle operations, proper h-cobordism product, compatible smoothing existence, and the original Poincare endpoint remain outside this contribution.
