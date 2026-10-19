# DS-076 STATUS — ACK + scope/draft committed; CP1–CP3 NOT yet compiled

**Status**: INCOMPLETE.  ACK written against packet `673306b4`; scope
`research/git_deepseek/DS-076-critical-fiber-capture/` created with a copied/extended environment and a
draft `CriticalFiberCapture.lean` that does **not** yet compile.  No checkpoint is claimed.

## What is set up (usable immediately)

* `environment.json` = root `actual_three_stratum_joint_patch` environment with the DS074 and DS075 object
  banks prepended; `compile.py` copied from the root scope.
* Draft proves the right *shape* for all three targets:
  * `critical_fibre_subset_allKernels (hc : c ∈ Icc u v)`, via the literal interior index
    `p = (x, ⟨hc-transported, hcrit⟩, hxg)`, `A.sameI p`, `F.interior.center p.val` and the chart
    `map_zero` (`χ 0 = p`);
  * `jointFunction_mfderiv_off_allKernels` via `allKernels_isCompact.isClosed`, the open complement
    neighbourhood and `jointFunction_off_allKernels`, then `Filter.EventuallyEq.mfderiv_eq`;
  * `jointFunction_slice_notCritical_off_allKernels` via the off-support equality, the moving-strip
    inequality, `|g x − c| ≤ a`, CP1 and CP2, then `b/4 ≤ 2(b/200)`-type contradiction.

## Concrete Lean errors blocking the draft (verbatim, first fixes needed)

1. `abbrev I_native` with the ascription `ModelWithCorners ℝ (MorseModel 5) (ModelProd …)` fails:
   `𝓘(ℝ, Euclidean4).prod (𝓡∂ 1)` has model `Euclidean4 × EuclideanSpace ℝ (Fin 1)`, **not**
   `MorseModel 5`.  Fix: drop the ascription (`abbrev I_native := ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))`) and
   use root's literal model expression, as root's `ActualJointPatch` does.
2. CP1's `InteriorAt` construction needs `g x ∈ Icc u v` (from `hgx` and `hc`), not `hc` directly.
3. `morseNorm` is not in scope at the top level: import/open `…Morse.CellAttachment` (or use the fully
   qualified `CellAttachment.morseNorm`).
4. `abs_add` is not a lemma name in this environment; the triangle bound
   `|g x − c| ≤ |g x − c + (b/4)(1−2s)| + |(b/4)(1−2s)|` must be built from `abs_le`/`abs_sub` and
   `linarith` explicitly.

## Next step

Apply the four fixes above in order; CP1 and CP2 are structurally complete and should compile after fixes
1–3, CP3 after fix 4 plus the `abs_le` decomposition of the strip inequality.  No support/derivative/
regularity premise for the target family was introduced; empty fibres and all indices remain legal.
