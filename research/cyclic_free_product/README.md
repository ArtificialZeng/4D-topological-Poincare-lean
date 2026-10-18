# Explicit free product of infinite cyclic groups

For every index type, including the empty type, `equivFreeGroup` constructs
an isomorphism from the actual indexed coproduct of `Multiplicative ℤ` to the
free group on that index type. Its forward map is the coproduct lift sending
an integer in factor `i` to the corresponding power of `FreeGroup.of i`.
Its inverse is the free-group lift of the actual unit generators of the factors.
Both inverse identities are proved from the two universal properties.

`equivFreeGroup_generator` identifies each actual factor's integer-one element
with `FreeGroup.of i`. Freeness is a proved conclusion, with no presentation or
free-group structure supplied as an assumption. This algebraic module does not
compute the fundamental group of a space without the separate geometric proof.

The frozen author gate compiles the whole source on official Lean 4.35.0 with
empty diagnostics, checks all ten public declarations against the three standard
axioms, and checks 2399 actual import-header dependency hashes before and after.
The full records are in `evidence/verification.json`.
