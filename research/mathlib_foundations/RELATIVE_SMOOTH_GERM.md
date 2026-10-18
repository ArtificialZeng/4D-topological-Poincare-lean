# Exact relative smooth-germ replacement

This is a Mathlib-only candidate extracted from an actual use in the Whitney boundary work. It is an elementary cutoff construction, not a claim of a new mathematical theorem, not an upstream contribution, and not a proof of the original four-manifold problem. No PR has been created.

## Encoded scope

`RelativeSmoothGerm.lean` uses standard `module` / `public import` / `public section` syntax. Its only direct import is `Mathlib.Analysis.Calculus.BumpFunction.Basic`. The checking environment has this research directory, ordinary Mathlib/package caches, and the official Lean toolchain; it has no DifferentialGeometry or Poincare4D path.

All statements allow arbitrary real normed domain `E` and codomain `F` and arbitrary `n : ℕ∞`. The codomain need not be finite dimensional, complete, or an inner product space.

1. `ContDiff.smul_of_tsupport_subset`: if `β : E → ℝ` is globally `C^n`, `f : E → F` is `C^n` on an open `O`, and `tsupport β ⊆ O`, then `x ↦ β x • f x` is globally `C^n`. No regularity of `f` outside `O` is assumed.
2. `ContDiff.exists_germ_replacement`, with `[HasContDiffBump E]`: given globally `C^n` `f₀`, locally `C^n` `f₁` on open `O`, and `p ∈ O`, construct globally `C^n` `g` with `g =ᶠ[𝓝 p] f₁`, `f₁ x = f₀ x → g x = f₀ x` at every point, `tsupport (g-f₀) ⊆ O`, and bounded topological support of the correction. The input `f₁` may be arbitrary outside `O`.
3. `ContDiff.exists_compactlySupported_germ_replacement`: under the additional `[FiniteDimensional ℝ E]`, replace bounded correction support by `HasCompactSupport (g-f₀)`. `HasContDiffBump E` remains explicit so the file only needs `BumpFunction.Basic`; `BumpFunction.FiniteDimension` supplies this instance automatically for a finite-dimensional normed space.
4. `ContDiff.exists_germ_replacement_relative`: if `f₁=f₀` on `O∩Z`, the same construction fixes the entire arbitrary set `Z`. No closedness or regularity of `Z` is required.

The exact source signatures, without specialized complex or four-dimensional aliases, are in the candidate. The witness is the literal formula `f₀ + β • (f₁-f₀)`, where a genuine smooth bump has support strictly inside `O` and is identically one near `p`. For each point, smoothness either follows from local smoothness of `f₁` or from the correction being identically zero in a neighborhood. The topological support conclusion gives exact equality with `f₀` outside `O`.

The infinite-dimensional conclusion deliberately has bounded support, not compact support. Smooth bumps can exist in infinite-dimensional spaces, while compact support of a nonzero continuous germ would impose local compactness; that strengthening is not claimed.

## Duplicate audit and dependency comparison

The inspected Mathlib snapshot is commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, verified with Lean 4.35.0. This audit does not assert priority or compatibility with every later Mathlib commit.

- `Analysis/Calculus/BumpFunction/Basic.lean` already provides `ContDiffBump.contDiff`, `eventuallyEq_one`, `tsupport_eq`, and finite-dimensional `hasCompactSupport`. These are the actual construction ingredients, not newly reimplemented bump existence.
- `Analysis/Calculus/BumpFunction/FiniteDimension.lean`, `exists_contDiff_tsupport_subset`, produces a scalar cutoff with controlled compact support and value one at a point. It is related infrastructure; it does not state the relative replacement result for an arbitrary normed target or fix every original agreement point.
- `Geometry/Manifold/SmoothApprox.lean`, `Continuous.exists_contDiff_approx_and_eqOn`, is a stronger approximation theorem in a different direction: it begins with a globally continuous map, approximates to prescribed precision, preserves a specified closed set and zeros, and uses finite-dimensional manifold/partition-of-unity infrastructure. The candidate here assumes no global continuity of `f₁`, requires exact germ equality, has an independently specified smooth baseline `f₀`, preserves all agreement points, and works in infinite-dimensional bump spaces. It does not reproduce approximation or partition of unity.
- `Geometry/Manifold/PartitionOfUnity.lean` already provides smooth scalar separation/cutoffs near closed sets. No such existence theorem is redefined here.
- Searches through the inspected calculus/bump and manifold sources did not find an exact version of the four signatures. This is a bounded source audit, not a novelty claim.

A second extracted specialized proof, `whitney_boundary_realization/OpenBandGluing.lean`, has lower upstream priority. Its compact-set neighborhood-shrinking step is already encoded more generally by `IsCompact.nhdsSet_inter_eq` in `Topology/Separation/Hausdorff.lean` (only `T2Space` needed); its closed-set normal-space version is `IsClosed.nhdsSet_inter_eq` in `Topology/Separation/Regular.lean`; the remaining continuous gluing is existing `ContinuousMap.liftCover`. A new generic wrapper should first be justified by concrete reuse rather than presented as a missing fundamental theorem.

## Provenance and verification

The specialized predecessor is our own `research/whitney_boundary_realization/RelativeSmoothGerm.lean`. Its cutoff proof was generalized to arbitrary `E/F`, arbitrary regularity order, and bounded support without finite dimensionality, and the smooth support-localization helper was extracted. No DifferentialGeometry/Poincare theorem or constant is used by this candidate. The scalar bump facts remain attributed to their existing Mathlib source, whose Apache-2.0 headers are unchanged. All canonical, reference, and previously frozen research files are untouched.

`relative-smooth-germ-freeze.json` fixes the candidate source SHA and the exact four public declaration names. `verify_relative_smooth_germ.py` clears and uses a fresh object directory, compiles the entire candidate, imports the fresh object to query all four declarations, records actual recursively parsed import-source closure and before/after source/configuration hashes, and rejects nonstandard axioms or proof placeholders. Author results are in `relative-smooth-germ-evidence/verification.json`; this is not an independent peer audit.

Author final verification completed successfully: one fresh complete source with empty diagnostics, all four public declarations using only `propext`, `Classical.choice`, and `Quot.sound`, 4,105 recursively resolved import sources and 4,108 tracked source/configuration/checker hashes unchanged. The candidate SHA is `4e4fd64a9aca85f34c86c047fc18f8c2fd4ca4d42e7311817c972b6efdca996c`. The source is now frozen pending independent review.
