# Compile and axiom receipt 66 — E2.6a: the torus model surface, the quarter rotation, vertical shears

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipt 65.
- Design: `E2-SIGMA-SOURCE-DESIGN.md`. It holds the hand computation of `Σ'` and the design of the source page chart
  `A` and `Λ_n`. It is not a Lean claim.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTorusMaps.lean`, 255 lines, sha256
  `a512b537a5431bb996c9f6f0a089179ae56dd18e8428a562be986074432b24b5`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2h.txt`).
- Owned audit (`AuditTorusMaps.lean.txt`): `AUDIT-TORUSMAPS owned declarations=38 nonstandard=0`
  (`audit-psi-e2h.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2h.lean.txt`, `control-psi-e2h.txt`; exit 1). Both fail semantically:
  1. The quarter rotation is claimed to fix `1/4`. The goal left is `I = 1`.
  2. A half-turn vertical shear is claimed lattice-compatible. A residue `m · I · (1/2)` is left.

## Proved

- **`torSurf_eq`.** The torus model `π '' Lpage ∪ π '' Lband` is exactly the complement of the open corner disk
  `cornerDisk = π '' ball 0 (1/40)`.
  - One direction uses the lattice-distance lemmas `lat_far_of_Lpage` and `lat_far_of_Lband`.
  - The other uses the `toIcoMod` representatives.
- **`qrotTor b`.** This is the quarter rotation `z ↦ ±i z` about the corner, as a torus homeomorphism.
  - `qrotTor_π` gives its value.
  - It preserves `cornerDisk` and `torSurf`: `qrotTor_cornerDisk`, `qrotTor_torSurf`.
- **`vShearTor`.** This is the vertical shear `z ↦ z + i h(Re z)` with `h (x + 1) = h x + k`, `k ∈ ℤ`, as a torus
  homeomorphism (`compat_vShear`, `shear_int`).
- **`vShearIso`.** Two shears with the same `k` are joined by the linear isotopy of profiles. It is a jointly
  continuous family of homeomorphisms with jointly continuous inverses, lattice compatible at every time
  (`compat_vShearIso`, `compat_vShearIso_symm`).

## Not claimed

`Σ'` in Lean, the source chart `A` and `Λ_n`, the isotopy `B A⁻¹ ≃ id`, the target cells, the window, E2, ψ.
