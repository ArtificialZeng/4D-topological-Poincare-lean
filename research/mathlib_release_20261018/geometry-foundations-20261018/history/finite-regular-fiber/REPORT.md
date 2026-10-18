# FiniteRegularFiber independent review

**FINAL PASS for the frozen one-source, six-public-declaration candidate.** No mathematical correction is required for the final source. This is a formal/library review, not an assertion of mathematical novelty or upstream Mathlib acceptance. No PR has been made.

The reviewed source is `research/mathlib_foundations/FiniteRegularFiber.lean`, SHA-256 `db5b2202116f405f34c463e62da89b219f4f718f48cb142ac3d15726c0849b4c`. I read the entire initial source and the entire revised final six-declaration source, checked the author's final PASS record and frozen manifest, then independently recompiled the whole final source. I did not edit any author source, canonical file, reference file, or configuration.

## Mathematical scope checked

1. `IsCompact.finite_fiber_of_eventually_ne` has a topological, relative-isolation hypothesis. The fibre `K ∩ f ⁻¹' {y}` is genuinely compact: the function is continuous on compact `K`, the target is T1, and the written proof uses T2 of the domain to treat `K` as closed. Each fibre point has a relative punctured neighborhood in `K` with no other point having value `y`. The proof converts this to an actual open neighborhood isolating that point in the fibre, and applies the existing theorem that a compact discrete subspace is finite. It does not make the incorrect inference that every discrete subset of a compact space is finite.
2. `HasStrictFDerivAt.exists_injOn_of_injective` separately proves local injectivity. On a finite-dimensional source over a complete nontrivially normed field, the injective derivative is anti-Lipschitz. Strict differentiability bounds the derivative error for all pairs in a neighborhood, with constant strictly smaller than the inverse anti-Lipschitz constant. The resulting restricted map is anti-Lipschitz and hence injective. The proof does not require surjectivity, equal source/target dimensions, target finite dimensionality, or target completeness. The zero-dimensional source is included through the native linear theorem's subsingleton case.
3. `IsCompact.finite_fiber_of_hasFDerivWithinAt` is the main weak derivative result. Differentiability is required only within `K`, at points of the selected fibre, with an injective continuous linear derivative. Native `HasFDerivWithinAt.eventually_ne` gives exactly the relative-isolation hypothesis of item 1. This uses neither strict differentiability nor C1 regularity. No `UniqueDiffWithinAt` hypothesis is smuggled in: the statement asks for a genuine derivative satisfying `HasFDerivWithinAt`, and only needs its isolation consequence, not uniqueness of that derivative.
4. `IsCompact.finite_fiber_of_hasFDerivAt` is the immediate ordinary-derivative specialization by restricting the actual derivative to `K`.
5. `IsCompact.finite_fiber_of_hasStrictFDerivAt` correctly reduces strict derivatives to ordinary derivatives. It no longer routes finiteness through the stronger local-injectivity conclusion.
6. `IsCompact.finite_fiber_of_contDiffAt` only uses C1 to obtain an ordinary Fréchet derivative at fibre points, then invokes item 4. Its target remains arbitrary dimensional and need not be complete.

The derivative theorems use a finite-dimensional domain over a complete nontrivially normed scalar field; the C1 convenience theorem specializes the scalar to `RCLike`. Continuity away from the fibre is required only on `K`; no global continuity or differentiability is assumed. Empty fibres, empty compact sets, and zero-dimensional domains do not create missing branches. Ordinary differentiability with injective derivative is never claimed to imply local injectivity of the whole function.

## Existing-library comparison

I read the relevant native proofs, rather than relying on their names: `HasFDerivWithinAt.eventually_ne` / `HasFDerivAt.eventually_ne` in `Analysis/Calculus/FDeriv/Equiv.lean`, `LinearMap.injective_iff_antilipschitz` in `Analysis/Normed/Module/FiniteDimension.lean`, `HasStrictFDerivAt.approximates_deriv_on_nhds`, the anti-Lipschitz perturbation argument, and the compact/discrete-subspace facts. Existing `ApproximatesLinearOn.injOn` is stated for an invertible `E ≃L F`; the candidate's strict-derivative helper also handles proper linear embeddings into a larger normed target. Existing covering-space fibre arguments use local homeomorphism data. The candidate is an elementary, general-purpose assembly of existing ingredients, with a useful weaker within-derivative API; this bounded local source comparison is not a novelty claim.

## Independent kernel and axiom evidence

The author announced final freeze and author PASS before I began peer compilation. My checker uses the root's strict Mathlib/package/toolchain environment, **removing the entire author research directory from the search path**. Its only project object directory is freshly cleared `evidence/objects`; no author object or DifferentialGeometry/Poincare cache can satisfy the candidate import.

- Official Lean 4.35.0 whole-source fresh compilation: exit 0, **0-byte diagnostics**.
- Every one of the six public declarations was imported from that fresh object and queried: exit 0, only `propext`, `Classical.choice`, and `Quot.sound`.
- All direct source imports are Mathlib imports. No project namespace, special option, sorry/admit/new axiom, or unresolved import appears.
- The independent recursive resolver recorded 4,117 candidate/import-source files and 4,121 tracked source/manifest/environment/checker hashes. Before and after hashes are equal, including the final source and author freeze manifest. This is this checker's recursively resolved source closure, not a count of new declarations; no author proof object is reused.
- Freeze SHA and the exact ordered six-public list agree with the final author manifest.

Machine evidence is `evidence/verification.json`, with logs, before/after hashes and exact resolved import-object paths beside it. Reproduction command: `python3 research/mathlib_foundations_peer_review_fibers/verify.py` from the workspace root. The conclusion concerns this encoded six-declaration candidate and the verified local Mathlib/Lean 4.35 environment; root is separately preparing a current-upstream environment.
