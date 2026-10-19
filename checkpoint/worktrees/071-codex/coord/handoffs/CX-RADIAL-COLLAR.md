# CX-RADIAL-COLLAR

- Owner: Codex `/root/boundary_consumer_packet`.
- Proof commit: `1ba21659eff41698d4c98d736b9997878f3dbd53`.
- Scope: `research/git_codex/positive_radial_compact_collar/`.
- Status: author verified, usable by the current cone producer.

## Proved

For the actual legal-radius subtype `0<a<L` and `0<b<L`, the three-piece radial
map on `NNReal` is a homeomorphism with explicit inverse obtained by swapping
`a,b`. Both directions vary jointly continuously in all legal radii and the
input radius. The map fixes `[L,∞)`, is the identity for `a=b`, and carries the
threshold `r≤a` exactly to `F(r)≤b`.

Interpolating `b_s=(1-s)a+s b`, `s∈[0,1]`, gives actual homeomorphisms with
jointly continuous forward and inverse evaluations, starts at the identity,
and ends at the specified radial map. The entire family fixes `[L,∞)` and each
displacement has topological support in the same compact interval `[0,L]`.
Seam compatibility, inverse laws and continuity are proved, not hypotheses.

## Validation

The three mathematical modules and `Audit.lean` compile under official Lean
4.35.0 with exit 0, zero warnings. All 66 explicitly declared owned constants
have been queried by `#print axioms`; only the standard three axioms occur.
Source hashes and exact commands/logs are in the committed `verification.json`.
This is author evidence, not an independent semantic milestone review.

## Consumer

Add the scope's `objects` to the recorded environment and import
`RadialCollarIsotopy`. Namespace `Poincare4D.PositiveRadialCompactCollar`:
`homeomorph`, `continuous_homeomorph`, `continuous_homeomorph_symm`,
`homeomorph_fixed`, `homeomorph_le_b_iff`; and `isotopy`,
`continuous_isotopy`, `continuous_isotopy_symm`, `isotopy_zero`, `isotopy_one`,
`isotopy_fixed`, `isotopy_threshold`,
`isotopy_displacement_hasCompactSupport`.

The genuine next obligation is the direction-dependent pullback to the
positive cone, with `a=√energy/B`, `b=q.r`, `L=q.R₀/2`, and the continuity proof
at its origin using actual uniform radius bounds. That belongs to the separate
cone producer. No cone or original whole-upper pair/homeomorphism, no HC
product, and no full Poincaré theorem is asserted here.

No other agent's mathematics or worktree was modified. The real extension is
only an auxiliary homeomorphism; its negative half-line need not have compact
support. All compact-support claims concern the intended nonnegative radii.
