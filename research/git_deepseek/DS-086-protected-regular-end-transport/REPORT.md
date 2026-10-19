# DS087 CP2/CP3 continuation report

Scope: `DS-086-protected-regular-end-transport/ProtectedRegularEndTransport.lean` only.
No new geometry, namespaces, sources, or claims.

## Repairs made (the two recurring issues only)

1. Sublevel membership terms in the CP2 point theorems and the matching CP3
   structure fields (8 sites): added an explicit
   `change g (bottom/top (U : Set P) x.val) ≤ a/b` before `rw [hbottom/htop]`,
   exposing the existing definitional `sublevel` membership; the hypothesis and
   point are unchanged.
2. CP2 fixed-point theorems and the matching CP3 structure fixed fields
   (4 + 4 sites): replaced the ill-typed subtype equalities between the
   `a`- and `b`-sublevel types with equality of underlying values
   `(map x).val = x.val` (and inverse/top mirrors), then applied the existing
   compiled CP1 `*_fixed` lemmas. This is the original physical point-fixing
   statement, not a weakened premise or a new implication.

No other edits; the downstream unknown-constant error disappeared with these
declaration fixes.

## Verified receipts (current source hashes)

- Main: `build/ProtectedRegularEndTransport-008.json` — exit 0, seconds 5.92,
  empty log (zero warnings/errors).
- Audit: generated all-owned audit for `ProtectedRegularEndTransport`, then
  `build/Audit-004.json` — exit 0, seconds 6.50, `COUNT 69`, standard axioms
  only (`propext`, `Classical.choice`, `Quot.sound`); no private/unsafe/partial/
  implementedBy/axiom violations reported.
- `READY_FOR_COMMIT.json` was generated from these existing receipts and its
  `source_files`/`checks` hashes match the current two saved Lean files.

## Final producer

`exists_protected_regular_end_transport` invokes the original protected regular
transport supplier once from `U/g/f0/f1/hg/hsub/baselines/d<a<b` and all-three-
strata regularity, then packages the same `R` into both original end maps and
both literal original sublevel maps with forward, inverse, and fixed-value
formulas. `U = ∅` remains covered; no desired `R`/maps/field/flow/trace premise
is added. No cancellation/Whitney/DET/product/Poincaré completion claim is made.
