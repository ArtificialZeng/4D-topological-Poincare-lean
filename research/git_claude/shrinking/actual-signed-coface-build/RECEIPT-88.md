# Compile and axiom receipt 88 — E2.10b: isotopy tools (inverse families by compactness, column and circle maps)

- Same task, CL-ACTUAL-BOUNDARY-PSI, the E2 mapping-class equation. Builds on receipts 62–63 (torus descent),
  83 (`IsoRel`) and 87 (`colMap`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiIsoTools.lean`, 251 lines, sha256
  `5d067beb4090f156c7bbb68db6a92ae2c89f6fc4eaa7b999af82a24e489a4415`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3d-IsoTools.txt`).
- Owned audit (`AuditIsoTools.lean.txt`): `AUDIT-ISOTOOLS owned declarations=21 nonstandard=0` (`audit-psi-e3d.txt`).
  Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e3d.lean.txt`, `control-psi-e3d.txt`; exit 1). All three fail semantically:
  1. Every degree-one lift is claimed strictly increasing. `linarith` cannot derive `f x < f y`.
  2. A family of bijections is claimed to be an isotopy rel the corner disk without fixing it. `rfl` cannot prove
     `F t x = x`.
  3. Every column map is claimed to be the identity. The goal left is `π (colMap φ g z) = π z`.

## Proved

- **`exists_inv_family`**: a jointly continuous family of bijections of a compact Hausdorff space, over the unit
  interval, has a jointly continuous family of inverses. The map `(t, x) ↦ (t, F t x)` of the compact space
  `I × X` is a homeomorphism.
- `torHomeo`: the homeomorphism of the torus given by a continuous bijection.
- **`IsoRel.ofFam`**: a jointly continuous family of bijections of the torus over `I` that fixes the closed corner
  disk is an isotopy rel the corner disk between its ends. No explicit inverses are needed.
- `shift_int`, `strictMono_of_period`, `surjective_of_period`: degree-one lifts. Strict monotonicity on one period
  gives strict monotonicity on `ℝ`, and continuity gives surjectivity.
- `colTor`, **`colTor_bijective`**, `continuous_colTor`: the torus column map of a strictly increasing degree-one
  `φ` is a continuous bijection.
- `continuous_descend_family'`: joint continuity of descended families over any parameter space.
- `circMap`, **`circMap_bijective`**: the circle map `x ↦ x + P x` with a strictly increasing lift is bijective.

## Not claimed

None of the following is proved here:
- any specific isotopy of the torus chain;
- `mono ≃ id`, E2, the window and ψ.
