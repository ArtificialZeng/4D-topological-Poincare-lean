# Actual microbundle pullbacks

Author source: `MicrobundlePullback.lean`, BODY FREEZE SHA256
`d306fafc456adfebfbbdffa95a9edde1263ac09c8969e2d824606e6298000490`.

Only the existing canonical `Poincare4D.Freedman.Smoothing.MicrobundleGerms` is imported. No ordinary-bundle representation, Euclidean local-homeomorphism theorem, or final triviality statement is an input.

## Actual objects and endpoint formulas

Namespace: `PunctureSmoothing.Microbundle`.

* `PullbackTotal ξ f` is the actual equalizer subset `{z : A × T | f z.1 = ξ.projection z.2}`, used as its literal subtype with the inherited topology.
* `pullback ξ f` is a genuine `Microbundle E A (PullbackTotal ξ f)`, with section `a ↦ (a, ξ.sectionMap (f a))` and first projection. Every local chart is constructed from an original microbundle chart. The target need only be an open neighbourhood of the zero section; no ordinary-bundle chart onto a whole fibre is assumed.
* `pullbackChart` actually pulls back a projection-preserving partial homeomorphism. On its source the formula is `(a,t) ↦ (a,e t)`. Its source and target are the inverse images of the original source and target. Off those domains the actual global functions use the corresponding section, ensuring the subtype constraint without imposing global continuity there.
* `GermEquiv.pullback g f` preserves the same actual sections and projections.
* `pullbackIdentityHomeomorph` identifies the identity pullback with the original whole representative total space by `(b,t) ↦ t`; the inverse is `t ↦ (ξ.projection t,t)`. `pullbackIdentityGermEquiv` proves section and projection preservation.
* `pullbackCompositionHomeomorph ξ f g` identifies the nested subtype with the composite-map pullback by `(a,(b,t)) ↦ (a,t)`; the inverse inserts `b=g a`. `pullbackCompositionGermEquiv` preserves the original section and projection. Thus interval-endpoint restrictions need not be silently treated as definitionally equal pullback types.
* `pullbackTrivialHomeomorph f` is an actual global product homeomorphism for the pullback of the trivial microbundle.
* `pullbackConstantGermEquiv (A := A) ξ b` gives an actual germ equivalence from `pullback ξ (ContinuousMap.const A b)` to `trivial E A`. One genuine original local chart at `b` supplies the whole construction. `pullback_constant_isTrivial` is its proposition-level consequence.

These constructions work for arbitrary topological base/total spaces and any topological model with a zero; no dimension, group, separation, compactness or contractibility hypothesis is needed. Constant pullback triviality concerns germs near the whole section, not a global homeomorphism from an arbitrary representative total space to a product.

## Verification

Official Lean 4.35.0 direct complete-source compilation returned exit 0 and an empty diagnostic log. The source was then frozen and independently recompiled for the author gate from an empty dedicated object directory (shared development objects excluded).

`pullback-evidence/verification.json`: **PASS**, session **94834**, fresh **1** complete source, **0** warnings/diagnostic bytes. Native `Lean.collectAxioms` checked all **79** compiled constants, including private/generated declarations; **16** are public (the extra generated public declaration is `pullbackChart.congr_simp`). Only `propext`, `Classical.choice`, `Quot.sound` occur. The actual loader/header comparison includes **3,056** recursively resolved real headers including implicit `Init`; all **28,687** tracked source/config/cache/sidecar hashes remained unchanged.

Commands, output hashes, exact loader paths, full declaration inventory and before/after hashes are under `pullback-evidence/`. Existing normal native/canonical caches are read-only reused prerequisites; this is not a whole-library rebuild or an independent mathematical review. The source-freeze record predates and explicitly marks the pending gate; final status is the completed verification JSON.

The Milnor homotopy theorem and its actual lifted representative remain separate downstream obligations. This source supplies their real pullback objects and endpoint identifications; it does not assert the homotopy theorem.
