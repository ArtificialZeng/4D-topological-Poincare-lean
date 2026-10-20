# Compile and axiom receipt 89 — E2.10c: the torus chain, first half (spiral profile, braid relation, column family)

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation, in the orientation of `s = false`. Builds on
  receipts 62–63 (`braidIso`, `braidTor`), 83 (`IsoRel`) and 88 (`IsoRel.ofFam`, column maps).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiChainA.lean`, 384 lines, sha256
  `8ee1ef2ad5c956052213a5bddd1c28b442569c91983dd7d56295b378f0452535`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3e-ChainA.txt`).
- Owned audit (`AuditChainA.lean.txt`): `AUDIT-CHAINA owned declarations=120 nonstandard=0` (`audit-psi-e3e.txt`;
  the count includes the structure projections and proof auxiliaries). Only `propext`, `Classical.choice`,
  `Quot.sound`.
- Controls (`ControlPsi-e3e.lean.txt`, `control-psi-e3e.txt`; exit 1). All three fail semantically:
  1. The interpolated spiral profile is claimed to vanish on the corner disk. The goal left is `π/2 = 0`.
  2. The column family is claimed to lose its net turns. The goal left is `gt 1 x + 2 = gt 1 x`.
  3. The end of the first half is claimed to be the bare twist `T_a`. The goal left is
     `π (T_b⁻¹ T_a T_b z) = π (T_a z)`.

## Proved

Throughout, `T_a = hShear stair` and `T_b = vShear (-stair)`. The braid parameters are `δ = 1/8`, `ε = 1/40`,
`R = 1/10`, so `braidT` fixes the closed corner disk (`braidT_fix`).

**Data.**
- `ColData`: a column map `(φ, g)` with `φ` strictly increasing of degree one, net vertical turn `2`, trivial on
  `|X| ≤ 1/8`.
- `SpData`: a spiral profile `β`, `π/2` on `[0, 1/40]` and `0` from `1/10`.

**The steps.** Each is an isotopy rel the corner disk.
- **`chainA1`**: `colTor φ g ∘ (−I · spiral β) ≃ colTor φ g ∘ braid 1`. The profiles are interpolated linearly,
  and every map of the family fixes the corner disk.
- **`chainA2`**: `… ≃ colTor φ g ∘ braid 0` (`= T_a T_b T_a`), by the braid isotopy reversed.
- **`chainA3`**: `… ≃ T_b^{-2} ∘ T_a T_b T_a`, by the linear column family `((1−t) φ + t id, (1−t) g + 2t stair)`.
  Every member is strictly increasing and bijective.
- **`chainA4`**: `… ≃ T_b^{-2} ∘ T_b T_a T_b`, by the braid isotopy.
- `braid2_col`: the end is `T_b^{-1} T_a T_b`, and `T_b^{-2} T_b = T_b^{-1}` holds exactly.
- **`chainA`**: the composite `IsoRel ((spH P).trans (colHom D)) ((braidT.H 2).trans (colHom colB2))`.

## Not claimed

None of the following is proved here:
- the second half of the chain (`T_b^{-1} T_a T_b ≃ W twTor W⁻¹`);
- the identification of the data with `Σ'_tor ∘ ρ`, and the mirror for `s = true`;
- `mono ≃ id`, E2, the window and ψ.
