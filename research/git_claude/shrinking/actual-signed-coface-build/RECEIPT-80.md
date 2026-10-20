# Compile and axiom receipt 80 — E2.8a: the page homeomorphisms and the stretch isotopy

- Same task, CL-ACTUAL-BOUNDARY-PSI, source isotopies. Builds on receipts 51 (`levelStr`, `pageStr`) and 60 (`τ`, the
  compact page).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiPageHomeo.lean`, 306 lines, sha256
  `9eeb2d8007e93999c2d4a6d4f74be06c4f9ac1dbacff5474319b90268d1f91b7`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2v-PageHomeo.txt`).
- Owned audit (`AuditPageHomeo.lean.txt`): `AUDIT-PAGEHOMEO owned declarations=76 nonstandard=0`
  (`audit-psi-e2v.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2v.lean.txt`, `control-psi-e2v.txt`; exit 1). All three fail semantically:
  1. The inverse return map is claimed to be the return map. `rfl` fails: `pageTauInv p` is not `pageTau p`.
  2. The stretch isotopy is claimed to end at the identity. The goal left is
     `pageStr θC (pageStr θF⁻¹ p) = p`.
  3. The level path is claimed to end at the floor level. The goal left is `thC = thF`.

## Proved

- **`pageTauHomeo`**: the return map `τ = flow (2π)` is a homeomorphism of the page, with inverse `flow (-2π)`.
- **`levelStr_strictMono`**: for `θ` in the level range, the level stretch is strictly increasing on all of `ℝ`.
  It is affine with positive slope on `[-ρ, ρ]`, since `eL θ < eR θ`.
- **`levelStr_surjOn`**: it maps the strip `(-2ρ, 2ρ)` onto itself, since it is the identity for `|x| ≥ ρ₁`.
- **`pageStrHomeo`**: `pageStr θ` is a homeomorphism of the page. It is a continuous bijection of a compact Hausdorff
  space.
- **`Iso X`**: isotopies, i.e. jointly continuous families of homeomorphisms over `[0, 1]` with jointly continuous
  inverses. Also defined: conjugation, and composition with a fixed homeomorphism.
- **`strIso`**: the stretch isotopy `P_t = pageStr (strLev t) ∘ pageStr θF⁻¹`.
  - `strIso_zero`: it is the identity at `t = 0`.
  - `strIso_one`: it is `pageStr θC ∘ pageStr θF⁻¹` at `t = 1`.
  - `strIso_of_not_mem_support`: it is the identity off the strip support.
  - Its inverses are jointly continuous: `(t, p) ↦ (t, pageStr (strLev t) p)` is a homeomorphism of the compact
    space `[0, 1] × Page`.

## Not claimed

None of the following is proved here:
- `Σ'_tor` and the ceiling correspondence;
- the twist interpolation `τ ≃ τ_a`;
- the torus chain;
- the window, E2, CP2 and ψ.
