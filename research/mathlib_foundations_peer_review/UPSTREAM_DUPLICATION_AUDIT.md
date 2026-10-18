# Read-only latest Mathlib duplication audit

Audited checkout: `research/mathlib_upstream`, commit
`fbc1661a327737928fe9d69b74f7deaa09eecfbc`. The checkout is clean and was not
modified. This is a source/API audit; it does not claim a Lean 4.36 compilation.
Root is performing that build. Exact file hashes and comparison with the local
Lean 4.35 pin are in `upstream-source-audit.json`.

## CompactImmersion's four statements

The earlier assessment remains valid in the newer checkout. Existing APIs are:

* `Mathlib/Analysis/Normed/Module/FiniteDimension.lean:232` —
  `LinearMap.exists_antilipschitzWith`, and line 243 —
  `LinearMap.injective_iff_antilipschitz`: one injective map has a positive
  lower bound. The compact continuous **family** and one uniform bound are
  the added packaging, not the one-map fact.
* Same file, line 264 — `ContinuousLinearMap.isOpen_injective`: injectivity is
  open for a finite-dimensional source. The new uniform perturbation theorem
  is a quantitative compact-family consequence of this established phenomenon.
* `Mathlib/Analysis/Calculus/MeanValue.lean:423` —
  `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`: the existing norm
  mean-value estimate is already used in the new lower-distance proof.
* `Mathlib/Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.lean:317`
  — `ApproximatesLinearOn.antilipschitzWith`: its displayed linear approximation
  is an equivalence `E ≃L F`. It is not a direct replacement for the new
  injective-map estimate with arbitrary target `F` and no surjectivity.

Whole-tree name/statement-pattern searches found no already-packaged uniform
compact-family lower bound, derivative-perturbation local lower-distance
estimate, or resulting uniform self-coincidence separation theorem. This
supports a small reusable API contribution; it is not a mathematical novelty
claim or proof of upstream acceptance. `MeanValue`, `FDeriv/Equiv`, and
`ApproximatesLinearOn` are byte-identical to the already-audited local pin.

## Distinct coincident pairs: existing pieces and the actual gap

For `P = { (x,y) ∈ s×s | x≠y ∧ f x=f y }`, uniform separation from the diagonal
makes `P` compact: it is the compact equalizer in `s×s`, intersected with the
closed condition `r ≤ dist x y`. The two current
`CompactSelfIntersections.lean` lemmas correctly package this argument. No
self-pair-specific theorem was found in the newer tree.

The **finite** endpoint should reuse the following native facts rather than
claiming them as new:

* `Mathlib/Topology/Compactness/Compact.lean:1054` —
  `IsCompact.finite`: compact plus `IsDiscrete` implies finite.
* `Mathlib/Topology/DiscreteSubset.lean:70` —
  `isDiscrete_iff_forall_mem_exists_isOpen`: actual isolating neighborhoods
  suffice for `IsDiscrete`.
* `Mathlib/Analysis/Calculus/FDeriv/Equiv.lean:323,337,355` —
  `HasFDerivWithinAt.tendsto_nhdsWithin_nhdsNE`,
  `HasFDerivWithinAt.eventually_ne`, and `HasFDerivAt.eventually_ne`.
  An anti-Lipschitz derivative isolates the relevant fibre at the point.
  Finite-dimensional source plus derivative injectivity supplies the needed
  anti-Lipschitz hypothesis by the existing `LinearMap` theorem above.

In particular, for `G(x,y)=f x-f y`, an injective derivative of `G` at every
distinct coincident pair already gives isolated zeros; **strict** differentiability
and an inverse-function theorem are not necessary for this isolation argument.
The derivative is genuinely `(u,v) ↦ Df(x)u-Df(y)v`, so an eventual finite
self-pair theorem must consume injectivity of this map (or an equivalent actual
transversality condition). Compactness alone does not imply finiteness of
self-pairs. No generic isolated-regular-fibre theorem with these hypotheses was
located in the newer tree; its short derivation from the listed APIs is useful
library packaging rather than a new isolation theorem.

An additional direct topological reuse point is
`Mathlib/Topology/SeparatedMap.lean:134`,
`isLocallyInjective_iff_isOpen_diagonal`. It makes the off-diagonal part closed
in the fibre product, suggesting a non-metric compact-self-pair compactness
generalization. The metric Lebesgue-number argument still has its own useful
quantitative separation conclusion.

## Candidate semantic pre-read status

The two existing compact-pair lemmas and `Applications.lean` were read in full.
No blocker was found: continuity is restricted to the actual compact set in
the first lemma; positive separation excludes the diagonal; the disk application
uses the minimum of two genuine uniform perturbation constants. Empty or
negative-radius closed disks are allowed and introduce no hidden positivity
condition. The application's global `C¹` hypothesis is stronger than the new
generic foundation requires, but is legal and convenient for recovering the
old consumer interface.

After the author's final freeze, the completed two-source/seven-theorem
independent Lean 4.35 gate passed; see `REPORT_SELF.md` and
`evidence_self/verification.json`. This source-only upstream audit does not
claim to be that kernel gate or a Lean 4.36 build. The original four-theorem
`CompactImmersion` independent gate remains recorded separately in `REPORT.md`.
