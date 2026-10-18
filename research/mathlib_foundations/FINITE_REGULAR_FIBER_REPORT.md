# FiniteRegularFiber: Mathlib-only candidate contribution

Author: `cell_stretching`. Status: **FINAL author PASS**, not a submitted PR and not a claim of mathematical novelty.

## Frozen source and actual verification

Source: `research/mathlib_foundations/FiniteRegularFiber.lean`, SHA256
`db5b2202116f405f34c463e62da89b219f4f718f48cb142ac3d15726c0849b4c`.
Freeze: `FiniteRegularFiber-freeze.json`. Reproducer: `verify_finite_regular_fiber.py`. Evidence: `finite_regular_fiber_evidence/verification.json`.

Official Lean 4.35.0 author session **29924 completed with exit 0**. The complete source was rebuilt into `finite_regular_fiber_objects` with empty diagnostics. All **six** public declarations have only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms. The actual header closure has **3,966** source modules; all **3,998** tracked source/configuration/checker hashes are unchanged. Forbidden tokens, unresolved imports and special options are empty.

This final gate uses the strict `environment.json`, containing only the local candidate directory, Mathlib/package objects and the official toolchain. There are **no Poincare4D or DifferentialGeometry source imports or search paths**. The file uses the ordinary `module`, `public import`, and `@[expose] public section` conventions, standard namespaces, and no `set_option` declarations. The early exploratory normal-project environment is not the final gate environment. No canonical, reference or project configuration source was edited.

## Main result, with the weakest implemented derivative assumptions

`IsCompact.finite_fiber_of_hasFDerivWithinAt` proves

```lean
(K ∩ f ⁻¹' {y}).Finite
```

from:

- an arbitrary complete nontrivially normed scalar field `𝕜`;
- a finite-dimensional normed source `E` over `𝕜`;
- an arbitrary normed target `F` over `𝕜`;
- `hK : IsCompact K` and `hf : ContinuousOn f K`;
- for each `x ∈ K` with `f x = y`, an actual continuous linear map `L : E →L[𝕜] F` with `HasFDerivWithinAt f L K x` and `Function.Injective L`.

It needs **no** strict differentiability, C1 hypothesis, derivative continuity, derivative surjectivity, target completeness, target finite dimension, equal dimension, convexity, properness, or initial fibre finiteness. The derivative is only required **within the same compact set** and only at the relevant fibre points. The source field's completeness is used by the existing finite-dimensional anti-Lipschitz theorem; for `ℝ` and `ℂ` it is automatic.

The input is not a desired finite-fibre answer. An injective derivative is converted using native `LinearMap.injective_iff_antilipschitz`; native `HasFDerivWithinAt.eventually_ne` then isolates the fibre point in the punctured relative neighborhood. The compact fibre is discrete and therefore finite.

Convenience endpoints retain the same arbitrary target:

- `IsCompact.finite_fiber_of_hasFDerivAt`: ordinary full derivative at the fibre points.
- `IsCompact.finite_fiber_of_hasStrictFDerivAt`: strict derivative at the fibre points.
- `IsCompact.finite_fiber_of_contDiffAt`: pointwise C1 at fibre points over `ℝ` or `ℂ`, with the actual `fderiv` injective.

The last two are corollaries of the ordinary derivative result; they do not falsely assert that strict/C1 regularity is necessary for finite fibres.

## Independent strict-derivative local-injectivity helper

`HasStrictFDerivAt.exists_injOn_of_injective` proves that an injective strict derivative on a finite-dimensional source gives a neighborhood on which the map is injective. Again the target need not be complete, finite-dimensional, equal-dimensional, or covered by the derivative.

The proof obtains a genuine anti-Lipschitz constant for the derivative, then uses strict approximation with a residual Lipschitz constant less than its inverse. `AntilipschitzWith.add_lipschitzWith` supplies local injectivity. This is the same mechanism already used in Mathlib's invertible-derivative approximation theorem, generalized here to an injective finite-dimensional-source derivative.

This helper is intentionally separate from fibre isolation. Ordinary differentiability with injective derivative at one point isolates **that point's value fibre**; it is not being incorrectly promoted to injectivity among every pair of nearby points.

## Topological engine and its hypotheses

`IsCompact.finite_fiber_of_eventually_ne` is a pure topological wrapper for the weaker necessary input: at each relevant fibre point, the remaining points in a punctured neighborhood **relative to K** have a different value. It assumes Hausdorff source, T1 target, compact `K`, and `ContinuousOn f K`.

The proof uses `hK.isClosed` to make the continuous relative fibre a closed subset of the compact set, so the source Hausdorff hypothesis has an explicit role in the current implementation. It extracts an open neighborhood isolating each fibre point, applies the existing discrete-subset characterization, then the existing `IsCompact.finite`. A possible future refinement of this wrapper's purely topological separation assumptions is not claimed or needed by the normed-space endpoints.

## Duplicate search and native reuse provenance

The following were searched/read in the **actually pinned Mathlib source tree** under `stable435/formal/.lake/packages/mathlib/Mathlib/`:

1. `Topology/DiscreteSubset.lean:70`: `isDiscrete_iff_forall_mem_exists_isOpen`.
2. `Topology/Compactness/Compact.lean:1054`: `IsCompact.finite`.
3. `Topology/ContinuousOn.lean:197`: `ContinuousOn.preimage_isClosed_of_isClosed`.
4. `Analysis/Calculus/FDeriv/Equiv.lean:336`: `HasFDerivWithinAt.eventually_ne`; line 355 gives the full-derivative specialization. **This native theorem removes the originally contemplated strict/C1 requirement.**
5. `Analysis/Normed/Module/FiniteDimension.lean:232–247`: injective linear maps from a finite-dimensional source have positive anti-Lipschitz constants.
6. `Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean:75–86`: `HasStrictFDerivAt.approximates_deriv_on_nhds`.
7. `Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.lean:106–108`: residual Lipschitz estimate; lines 317–333: the existing invertible-derivative anti-Lipschitz/local-injectivity argument.
8. `Analysis/Calculus/ContDiff/RCLike.lean`: C1 gives the actual ordinary/strict derivative. The C1 fibre corollary only uses its ordinary derivative.

The bounded duplicate search covered compact/discrete subset, local-homeomorphism/proper-map and calculus inverse-function modules, plus searches for finite fibre/preimage wrappers in the pinned source tree. No exact compact-fibre wrapper with the implemented within-derivative/injective signature was found. This is a bounded code search, **not** proof that no equivalent theorem exists elsewhere, nor a novelty claim. The local-injectivity argument follows the native anti-Lipschitz-plus-Lipschitz proof; the remaining contribution packages those native facts into reusable weak-assumption compact-fibre interfaces.

The earlier project-specific equal-dimensional `finite_regular_fiber_on` supplied the motivating consumer but is not imported, copied as a theorem assumption, or required by this file. Apache 2.0 provenance is retained through the source header and ordinary Mathlib imports. The candidate has not been sent to Mathlib or any external service.
