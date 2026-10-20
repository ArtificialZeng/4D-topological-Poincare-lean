# Compile and axiom receipt 93 — E2.11: the window parametrization `Ξ` from the E2 isotopy

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 79 (the floor correspondence `A`), 82 (the ceiling chart
  `G1`) and 92 (`isoRel_mono`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiWindowParam.lean`, 124 lines, sha256
  `f65b0b614b8a5ac64e28d9a1103ce17231e0e6221e90aca6e68d12131075ac3f`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3i-WindowParam.txt`).
- Owned audit (`AuditWindowParam.lean.txt`): `AUDIT-WINDOWPARAM owned declarations=5 nonstandard=0`
  (`audit-psi-e3i.txt`). `#print axioms exists_window_param`: `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3i.lean.txt`, `control-psi-e3i.txt`; exit 1). All three fail semantically:
  1. Every torus homeomorphism is claimed to preserve the model surface. `rfl` cannot prove `f x = x` on the corner.
  2. The restriction is claimed to be the identity. The goal left is `f m = m`.
  3. The window parametrization is claimed to start at the ceiling chart. The type mismatch is `A p` against
     `G1⁻¹ p`.

## Proved

- `torSurf_iff_of_fix`, `restrictSurf`: a torus homeomorphism that fixes the closed corner disk preserves the model
  surface, and restricts to a homeomorphism of it.
- **`exists_window_param`**: for both signs, with `hRegion s` and `kW0 s = −εS`, there is a homeomorphism
  `Ξ : Page s × I ≃ₜ torSurf × I`, `Ξ (p, t) = (H_t⁻¹ (A p), t)`, where `H` is the isotopy of `isoRel_mono`.
  It satisfies:
  - it preserves the time coordinate;
  - `Ξ (p, 0) = (A p, 0)`, the window floor correspondence;
  - `Ξ (p, 1) = (G1⁻¹ p, 1)`, the window ceiling correspondence;
  - `Ξ (p, t) = (A p, t)` whenever `A p` lies on the closed corner disk, so the outer ring is fixed.

For any target product `Φ : torSurf × I ≃ₜ Y` (Codex's contract `FullProductExists`), `Ξ.trans Φ` is the window
map `windowCol (p, t) ↦ Φ (K_t p, t)`. Its floor, ceiling and outer-ring values are `Φ (A p, 0)`,
`Φ (G1⁻¹ p, 1)` and `Φ (A p, t)`.

## Not claimed

None of the following is proved here:
- the product `Φ` (Codex's open obligation);
- the identification of the source window `windowCol '' (Page × I)` with its region of the small boundary;
- the gluing CP2, ψ and CP3.
