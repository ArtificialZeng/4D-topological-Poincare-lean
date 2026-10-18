# CompactImmersion — independent review PASS

Reviewed the entire final source, including its two private lemmas and all four
public theorems. No mathematical or implementation defect was found. The source
was not edited.

Frozen source SHA256:
`e5eff644badafd85959e3e15d344641d574c350d85d4f89dce6de5c15618fb64`.
Independent official Lean 4.35 fresh compilation returned exit 0 and an empty
diagnostic log. All four public theorems were individually queried; their only
axioms are `propext`, `Classical.choice`, and `Quot.sound`. Their full types were
also printed. The actual recursive explicit-import closure comprises 3957 source
headers; those and five configuration/checker files (3962 tracked hashes) were
unchanged before/after. There are no unresolved imports or forbidden proof
tokens. The environment has no project-canonical or differential-geometry
reference path. Existing Mathlib objects were reused; this was not a full fresh
Mathlib rebuild. Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`,
and the two independent compiler logs. The completed run was session `84130`.

## Mathematical scope checked

At lines 28–64, compactness of the parameter set times the finite-dimensional
unit sphere gives a positive minimum of `‖A x u‖`. Injectivity is used to exclude
zero, and normalization extends the bound to every vector. The separate empty
product branch correctly handles both empty parameter sets and zero-dimensional
source spaces. There is no hidden nonempty, target-completeness, or
target-finite-dimensionality condition.

At lines 84–90, an arbitrary field `B` need not be continuous: operator-norm
closeness alone and the preceding uniform lower bound preserve injectivity.
At lines 92–141, the existing norm mean-value estimate is applied to `g - L`
on the actual segment `[x,y]`. Convexity keeps that segment in the original
compact set, so the theorem genuinely requires differentiability of `g` only
at points of that set. Uniform continuity of `A` supplies one radius for all
points and all perturbations. The conclusion is a local distance lower bound,
not global injectivity. The last theorem correctly deduces uniform separation
of distinct coincident source points; it does not assert absence of distant
self-intersections.

## Existing Mathlib overlap and contribution assessment

The pinned local Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`.

* `Analysis/Normed/Module/FiniteDimension.lean:232,243` already contains
  `LinearMap.exists_antilipschitzWith` and
  `LinearMap.injective_iff_antilipschitz` for one map with finite-dimensional
  source. The new first theorem packages a **uniform** positive lower bound
  for a compact continuous parameter family.
* The same file at line 264 already proves
  `ContinuousLinearMap.isOpen_injective`. The new perturbation theorem is its
  quantitative compact-family consequence, rather than a replacement for the
  existing openness theorem. The existing API is also confirmed in the
  [official documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Normed/Module/FiniteDimension.html).
* `Analysis/Calculus/MeanValue.lean:423` already provides
  `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, which the private
  derivative-estimate proof actually reuses.
* `InverseFunctionTheorem/ApproximatesLinearOn.lean:317` has
  `ApproximatesLinearOn.antilipschitzWith`, but its linear approximation is a
  continuous **linear equivalence**. It therefore does not directly replace
  the present arbitrary-target injective-map estimate. See the
  [official API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.html).

No identical compact-family/convex-set endpoint was located in the audited
Mathlib calculus and normed-module sources; this is an API assessment, not a
claim of new mathematical research or a promise of upstream acceptance. The
four statements are reasonable self-contained library candidates. Their real
generality is useful: finite-dimensional real source, arbitrary normed real
target, and no derivative regularity of the perturbation beyond the stated set.

The two public imports are justified by the proof as written: `MeanValue`
provides the segment estimate; `FiniteDimension` provides real finite-dimensional
properness/unit-sphere compactness. There is no smaller finite-dimension module
in the audited local tree that supplies that same instance. Splitting linear
family estimates from calculus estimates might improve eventual file placement,
but is not necessary to validate the current module. No import change is
requested by this review. No PR or canonical modification was made.
