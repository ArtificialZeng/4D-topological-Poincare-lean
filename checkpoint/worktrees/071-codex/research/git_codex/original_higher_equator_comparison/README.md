# Original higher-equator differential comparison

Update: [STAGE3.md](STAGE3.md) records the now-proved original index-three
relative comparison; [STAGE2.md](STAGE2.md) records the original index-two
comparison and actual three-equator piece comparisons. The
stage-one description below remains the historical first delivery.

Task CX-ORIGINAL-HIGHER-EQUATOR-COMPARISON; author Codex.

## Proved stage: the literal two-handle equator

`LashofOriginalHigherEquatorComparison.twoEquator_differential_homotopy_equivalence`
proves a genuine two-sided simplicial homotopy inverse for the original
`differential (E := LashofTwoHandleGeometry.Space) Space Space
LashofHigherHandleTargets.twoEquator`. It has no mathematical input premises.
The ordinary product source, formal model, and target are retained literally.
The actual differential is the topological tangent-microbundle germ map, not a
smooth Fréchet derivative.

`TwoEquatorSlices.lean` proves that this exact equator is the disjoint union
of `{(0,-1)} × closedBall 0 1` and `{(0,1)} × closedBall 0 1` in the original
`Plane × Plane`. Its original sphere equation and first-coordinate equation
force the remaining coordinate to be ±1. Each slice is compact and convex,
and its actual differential comparison is supplied by the normed-space
compact-convex theorem at proof `19e2e2447caf5afe78f40aaa08460ef8cd0e9317`.

`DisjointDifferentialComparison.lean` proves the generic assembly, reusing
the existing regular and formal uniform-germ disjoint closed-cover gluing.
The inverse is pasted from the two genuine piece inverses; both complete
simplicial homotopy maps are pasted using differential restriction naturality.
No common infinite-parameter neighbourhood, hidden compatibility, RLP,
source/model equivalence, or whole-equator comparison is supplied.

## Source and consumer

This is the local handle-comparison mechanism in Lashof's immersion proof,
with original handle definitions and differential already used by the
existing `higher_handle_descent` and `whole_attaching_formal_comparison` chains.
It is an explicit elementary equator decomposition and actual germ gluing,
not an additional assumption about Freedman's theorem. The immediate consumer
is strict pullback descent on the original index-two attaching set, combining
its two hemisphere comparisons, the original half-to-equator restriction
fibration, and the Kan pullback comparison `f5c4cd909a4261f6d9ba12d3b05eac288da1804b`.
This packet does not assert those remaining assembled inputs are all done.

## Exact remaining index-three targets

`ThreeEquatorTargets.lean` defines, in the original Three.Space:

- `threeSecondNegative = {x | x ∈ threeEquator ∧ x.1 1 ≤ 0}`;
- `threeSecondPositive = {x | x ∈ threeEquator ∧ 0 ≤ x.1 1}`;
- `threeSubEquator = {x | x ∈ threeEquator ∧ x.1 1 = 0}`.

`ThreeOriginalComparisonOn K` is the literal differential two-sided inverse
proposition on K. Its definition and four type checks are a specification,
not proofs. The subequator has two convex slices `(0,0,±1) × D¹`; the curved
second halves need actual ambient chart flattening with the x₀=0 condition
retained. Their restriction fibrations and pullback assembly remain separate
inputs. No full three-equator or whole higher-handle result is claimed here.

## Verification

Three proof modules plus the target specification and audit compiled with
official Lean 4.35.0, zero errors/warnings. The audit queries all 11 public
stage-one definitions/theorems and returns only propext/Classical.choice/
Quot.sound. Exact commands and final logs are in author-verification.json.
Run `python3 research/git_codex/original_higher_equator_comparison/compile.py
TwoEquatorSlices DisjointDifferentialComparison TwoEquatorDifferential
ThreeEquatorTargets Audit` from the Codex worktree. Imported libraries were
not rebuilt. Exploratory failed smoke remains in development and is not
imported. This is author verification; independent review belongs to the
next substantive assembly milestone. No original global smoothing, DET,
Casson standardness, or Poincaré theorem is claimed.
