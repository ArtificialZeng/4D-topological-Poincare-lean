# Actual mutual separation in the supported inverse-pair model

Source: `formal435/Poincare4D/MutualSeparation.lean`.

The module proves that for a compact metric ambient space, a sigma-compact
nowhere-dense set `A` with `HasFlatCellNeighborhoods`, an open set `V` with
`A ⊆ V`, and any initial `p : SupportedInversePair V`, one can choose a
homeomorphism `H` fixing the complement of `V`, arbitrarily close to `p` in
both forward and inverse uniform distance, satisfying both

```
Disjoint (closure A) (H '' A)
Disjoint A (closure (H '' A))
```

This is actual mutual separation, rather than just disjointness of the two
unclosed sets. The hypotheses do not include `closure A ⊆ V`.

## Proof

`invertSupported` exchanges the two actual continuous-map coordinates.
It preserves the inverse equations and the outside-`V` fixing condition,
is involutive, and is an isometry for the product sup metric. This constructs
an actual homeomorphism `supportedInversion` of the complete supported model.

Let `F` consist of supported homeomorphisms with `H '' closure A` disjoint
from `A`. The prior flat-neighborhood construction proves `F` dense: it
avoids `A ∩ V`, which equals `A`. Compactness of `closure A` and
sigma-compactness of `A` prove `F` is `Gδ`. Inversion carries this to another
dense `Gδ` set. Their intersection is dense by Baire. The module proves that
membership in this intersection is equivalent to the two closure-disjointness
conditions displayed above. Metric closeness of the chosen inverse pair
provides both requested uniform estimates.

## Exact scope for later geometric replacement

The theorem's new image set is `H '' A`. It does not preserve a separately
prescribed image set `B'` under replacement of an initial homeomorphism `i`:
an earlier equality `i '' B = B'` need not remain true with `H` in place of
`i`. If the replacement application requires that equality, it must either
allow `B'` to be the newly constructed image or independently prove an
additional constraint on the perturbation. No such constraint is hidden in
this module.

For the suggested specialization `A = S \ U` and `V = Uᶜ`, `V` must be open
(for example, `U` closed); the stated sigma-compactness, nowhere density, and
flat-neighborhood input for `A` must also be supplied. Mutual separation does
not supply those inputs by itself.

## Verification

`lake build Poincare4D.MutualSeparation` succeeded on Lean 4.35.0-rc3, 3188 jobs,
with no warnings or errors. All 13 declarations were audited with
`#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur.
No `sorry`, `admit`, new axiom, `opaque`, or `unsafe` declaration occurs in
the source.

Exact source hashes, command, and version are in `build.json`; actual outputs
are in `build.log` and `axioms.log`. `AxiomAudit.lean` and `axioms.json` retain
the audit input and summary. The main aggregate was not modified.
