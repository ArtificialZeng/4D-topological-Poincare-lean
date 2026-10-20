# DS097 — opposite-sign pairing from a vanishing signed sum

`OppositeSignPairing.lean` proves the exact packet theorem
`Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing`: for any finite
type `I`, any sign map `I → ℤ` with values in `{1, -1}`, and vanishing signed
sum, there is an involutive fixed-point-free equivalence of `I` reversing every
sign.  There is no pairing, cardinality equality, or `Nonempty I` premise, and
the empty type is admitted.

The proof computes the positive and negative cardinalities with
`Finset.sum_boole`/`Finset.card_filter`, derives their equality from the zero
signed sum, obtains an equivalence of the two subtypes from
`Fintype.equivOfCardEq`, and swaps the subtypes with that equivalence and its
inverse.

`python3 build.py OppositeSignPairing` compiled the main module with exit 0
(receipt `build/OppositeSignPairing-004.json`, source sha256
`ccb7dd9f9d728e8157eac4db0e358e8ca905f2d979f95ff57b2e2c72c8706485`, empty log).
`python3 build.py Audit` then compiled the all-owned audit with exit 0 (receipt
`build/Audit-002.json`, log `build/Audit-002.log`).  The audit covers all five
declarations owned by `OppositeSignPairing`, checks every transitive axiom set is
within `{propext, Classical.choice, Quot.sound}`, rejects owned axioms, unsafe,
partial, and `implementedBy` declarations, and checks the empty-type instance.
No `sorry`, `admit`, custom axiom, or unsafe declaration is used.

This is only the finite combinatorial pairing.  It does not define geometric
intersection signs, prove a geometric intersection number is zero, supply
algebraic or geometric dual spheres, construct disks or Whitney moves, or prove
DET or the Poincare conjecture.  Those geometric inputs remain separate.
