# Actual finite-kink whole-space retraction and homotopy type

The three sources treat the existing actual `FiniteKinkPlumbing.Space sign`
for every natural number `n` and `sign : Fin n → Bool`, including `n=0`.

`FiniteKinkRetraction` contracts the actual outside normal disk and applies
the existing physical local-axis homotopy separately to every local piece.
All `2*n` port equations hold for every time. These equations descend the
function through the actual adjunction, and the quotient-product lifting
theorem proves joint continuity. At time one its image lies in the outside
zero section together with all local axes; every point of that literal subset
is fixed throughout. The entire outer mark retains its base coordinate and
undergoes exactly the displayed normal contraction.

`FiniteKinkCoreRange` proves that this literal subset equals the range of the
actual single disk constructed in `finite_kink_core`. Both inclusions use
actual representatives: every local-axis coordinate comes from the source
point `center a + z`, whose norm is strictly bounded by the outer disk radius.
The core is therefore the actual strong deformation retract, with no supplied
spine or range-identification hypothesis.

`FiniteKinkHomotopyType` composes this whole-space retraction with the actual
core-to-real-diameter retraction and exact interval quotient constructed in
`finite_kink_core_graph`. Its inverse on every quotient representative is
definitionally the actual core disk applied to the real-axis inclusion. The
unpinched `n=0` case is included. This establishes an actual homotopy type, not
a regular-neighborhood or homeomorphism classification.

The proofs generalize the canonical two-kink retraction by retaining all local
formulas and explicitly indexing the outside disk and finite sigma family.
The finite core and graph sources are frozen research dependencies; imports
must be migrated together if these sources are integrated into the canonical
project, to avoid importing duplicate raw and canonical module identities.

All three complete sources first compiled with empty diagnostics on official
Lean 4.35.0. The full author gate is `verify.py`; its authoritative result is
`evidence/verification.json`. It freshly compiles the three sources, queries
all 28 public declarations and checks source/configuration hashes and forbidden
proof tokens. Independent peer review is a separate requirement before
integration. No framing, finite-tower standardness, ambient insertion, Casson
standardness or original Poincaré endpoint is claimed here.
