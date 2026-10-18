# Independent review: RelativeSmoothGerm

**FINAL PASS.** Reviewer: `cell_stretching`, independent of author `supported_avoidance`. The complete frozen author source and the actually used Mathlib bump-function construction were read. No mathematical blocker or required source repair was found.

## Frozen source and fresh verification

Reviewed source: `research/mathlib_foundations/RelativeSmoothGerm.lean`.

SHA256: `4e4fd64a9aca85f34c86c047fc18f8c2fd4ca4d42e7311817c972b6efdca996c`.

All four public declarations were independently scanned against the frozen manifest:

1. `ContDiff.smul_of_tsupport_subset`;
2. `ContDiff.exists_germ_replacement`;
3. `ContDiff.exists_compactlySupported_germ_replacement`;
4. `ContDiff.exists_germ_replacement_relative`.

Session **39274 completed with exit 0**. The author directory was removed from `LEAN_PATH`, not merely placed behind the fresh-object directory. Only the independent `objects` directory, Mathlib/package objects, and the official toolchain remain. The entire author source was rebuilt from source into that independent directory, with zero diagnostics. Its author's existing object cannot supply the audited module. All four public axiom queries report only `propext`, `Classical.choice`, and `Quot.sound`.

The actual header closure, including implicit `Init`, contains **4,105** sources. All **4,139** tracked source/configuration/manifest/checker/probe hashes are unchanged; the frozen source SHA matches. Forbidden tokens, special options, unresolved imports and warnings are empty. The frozen source, canonical code, references and configurations were not edited.

The official tested compiler is **Lean 4.35.0**. This report does not claim a completed 4.36 compatibility check; that is the parent's separate build.

Evidence: `evidence/verification.json`, complete-source/public-axiom logs, before/after hashes, fresh-object hashes, exact commands/environment and frozen-author manifest. Reproduce from the project root:

```text
python3 research/mathlib_foundations_peer_review_germ/verify.py
```

## Proof and hypothesis review

### Global smoothness from a local factor

The first helper assumes a globally `C^n` scalar multiplier whose **entire topological support** lies inside the open domain where the other factor is `C^n`. At a support point both factors are smooth in a genuine neighborhood. Outside the topological support, the multiplier is identically zero on a neighborhood, so the product agrees there with the constant zero function, regardless of the second factor's behavior outside the open domain. These two cases cover every point, including support-boundary points. There is no missing zero-extension regularity assumption at that boundary.

### Actual bump and exact local replacement

For `p ∈ O`, the construction selects a genuine positive `ε` with `ball p ε ⊆ O`, and a Mathlib `ContDiffBump p` with inner radius `ε/4` and outer radius `ε/2`. Native `tsupport_eq` gives the **whole closed** support ball; the strict outer-radius margin proves that it lies in `O`. No finite-dimensional compactness is used at this step.

The literal map is

```text
g(x) = f₀(x) + β(x) • (f₁(x) - f₀(x)).
```

The helper makes the correction globally `C^n` even though `f₁` is only smooth on `O`. The native bump is one on a neighborhood of `p`, yielding `g =ᶠ[𝓝 p] f₁`. At **every** original agreement point `f₁(x)=f₀(x)`, the correction is algebraically zero, so `g(x)=f₀(x)`. This argument is not restricted to `O`; agreement points outside `O` are also included.

`tsupport (g-f₀)` is contained in the bump's actual closed-ball topological support. Hence it lies in `O` and is bornologically bounded. This is an actual support estimate, not an assumed output-support field.

### Dimension and codomain requirements

The arbitrary-dimensional construction requires `[HasContDiffBump E]` only on the **source**. It does not assert that every infinite-dimensional normed space admits such a bump. The codomain `F` is any real normed space; it needs neither `HasContDiffBump F`, finite dimension, nor completeness.

The finite-dimensional corollary adds `[FiniteDimensional ℝ E]`. It uses that the correction's topological support is closed and bounded in that finite-dimensional real normed source, and therefore compact. No finite-dimensional hypothesis is silently used in the preceding arbitrary-dimensional result.

In infinite dimension, **bounded support is not compact support**. Nor does this theorem assert a bound on the correction's image or a uniform C0-error estimate; a function smooth on a bounded noncompact set can be unbounded. The types correctly state `IsBounded (tsupport correction)`, not `IsBounded (range correction)`. The introductory module description is precise in that sense.

### Relative-set preservation

The last theorem assumes agreement only on `O ∩ Z`. For a point of `Z` inside `O`, it invokes the all-agreement-points property. For a point of `Z` outside `O`, the correction's support inclusion forces its value to be zero. Thus **all** of `Z` is fixed. This is exact pointwise agreement on `Z`; it is not a claim that the original germ or derivative is fixed at every point of `Z` inside `O`.

## Independent validation of all outside-domain germs

The source does not list the following implication as a separate output clause, but it is genuinely implied by the returned closed-support inclusion: if `x ∉ O`, then `x` is outside the correction's **topological** support. Its open complement is a neighborhood of `x`, on which `g-f₀` vanishes. Thus `g =ᶠ[𝓝 x] f₀` for every such point, including points on the boundary of `O`.

`evidence/OutsideGermProbe.lean` independently consumes the actual `exists_germ_replacement` theorem and proves this full `∀ x ∉ O` germ-preservation conclusion, while retaining all original agreement points. It compiles with empty diagnostics in the same strictly isolated environment and with arbitrary source/codomain dimensions. Its two probe lemmas are validation evidence, not additional author declarations or a new upstream module.

Two preliminary peer-only probe issues were repaired without changing the frozen source: an implicit function argument needed to be made explicit, and unused normed-space section variables were omitted from the purely support-theoretic probe. Their logs are preserved under `evidence/attempt-1-probe-inference` and `attempt-2-probe-section-vars`. The author whole source and all four axiom queries passed on every attempt. The authoritative final verification is the top-level `evidence/verification.json`.

## Scope

This is an exact scalar-cutoff germ replacement for maps into a real normed vector space. It does not claim smallness in value/derivative, immersion/injectivity preservation, an ambient diffeomorphism, image-constraint preservation, an extension into an arbitrary manifold, or a four-dimensional Whitney/Casson endpoint. Within its actual hypotheses and these limits, the mathematical proof and all public kernel queries pass independent review.
