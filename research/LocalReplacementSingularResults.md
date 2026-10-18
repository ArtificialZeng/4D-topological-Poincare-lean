# Exact local singular-set transport

**Subsequent assembly update (2026-10-16):** The regularity, mutual separation,
common-region gluing and exact whole common graph listed below as future work
have since been constructed in `LocalReplacementAdmissibility`,
`LocalReplacementCommonGraph`, and `AdmissibleLocalReplacement`.
`AutomaticSingleCell` constructs the complete local admissible update without
assumed retaining-cell, stretching-map or cell-extension data. Finite and
infinite iteration remain unproved; the original benchmark remains unproved.

`formal435/Poincare4D/LocalReplacementSingular.lean` extends the actual local
replacement construction without adding any new axioms or assumed replacement
formulas.

## Exact fiber equivalences

The only extra hypothesis is `i '' B = B'`. No continuity assumptions on `r,s`,
no boundary compatibility, and no assumption that `s` is nonsingular over `B`
are needed for these set-theoretic statements.

- The new map preserves exactly the inverse-image cell: `s' ⁻¹' B = s ⁻¹' B`.
- For `a ∉ B`, the new fiber over `a` is explicitly equivalent to the old
  `s`-fiber over `a`, by the identity on underlying points.
- For `a ∈ B`, the new fiber over `a` is explicitly equivalent to the old
  `r`-fiber over `i a`, by restricting `j.symm` and `j`.

Consequently the code proves the exact formula

`Sing(s') = (Sing(s) \ B) ∪ (B ∩ i ⁻¹' Sing(r))`.

This formula is derived from the actual equivalences, not assumed as input.

## Freedman's three pieces

Put `A = Sing(r) \ Sing(s)`, `Beta = Sing(s) \ Sing(r)`,
`C = Sing(r) ∩ Sing(s)`, and `P = i ⁻¹' Sing(r)`. Assume:

- `U ⊆ B`, and `i` fixes `U` pointwise;
- `Sing(r) ⊆ B'`;
- `Sing(s)` is disjoint from `B`;
- `(Sing(r) \ U)` and `(P \ U)` are disjoint, as ensured by the geometric
  perturbation step in the printed proof.

The theorem `singularPartition_localReplacementBase` proves all three exact
identities:

`A' = A \ U`, `Beta' = Beta ∪ (P \ U)`, `C' = C ∪ (A ∩ U)`.

The stronger separatedness, sigma-compactness, tameness, and nowhere-density
properties needed for full admissibility still require their geometric proofs.

## Actual homeomorphisms on the common pieces

For every inner set `D ⊆ U`, `localReplacementCoreHomeomorph` explicitly
restricts `j` to a homeomorphism `r ⁻¹' D ≃ₜ s' ⁻¹' D`. Under the original
boundary-singleton hypothesis its graph is exactly `R'` on that region.

For every protected set `C` disjoint from `B`, the inverse-image set and the
restricted relation are unchanged. An actual old homeomorphism is transported
by `localReplacementProtectedHomeomorph`, and its graph is proved to remain
exactly the restricted graph of `R'`.

Gluing the protected old `C` and the added `A ∩ U` pieces using their geometric
separation remains a separate step; neither the full Lemma 9.2 nor the four-
dimensional Poincare benchmark is claimed here.

## Verification

`lake build Poincare4D.LocalReplacementSingular` succeeds with Lean 4.35.0-rc3,
zero warnings. All 16 checks in `research/LocalReplacementSingularAxiomAudit.lean`
report only `propext`, `Classical.choice`, and `Quot.sound`.
