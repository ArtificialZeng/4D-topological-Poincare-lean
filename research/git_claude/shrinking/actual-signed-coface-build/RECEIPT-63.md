# Compile and axiom receipt 63 — E2.4: the torus, descent of plane isotopies, and the braid isotopy on the torus

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipt 62. Route: `E2-TORUS-ROUTE.md`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTorusDescent.lean`, 235 lines, sha256
  `c3fd5f9b8b9634bafd704e425117835320316cd34b330d2a99d4802e97afcbb7`. It imports `ActualBoundaryPsiTorusCore` and
  Mathlib (`AddCircle`, quotient groups).
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2d.txt`).
- Owned audit (`AuditTorusDescent.lean.txt`): `AUDIT-TORUSDESCENT owned declarations=70 nonstandard=0`
  (`audit-psi-e2d.txt`).
  - Only `propext`, `Classical.choice`, `Quot.sound` are used. There is no `sorry`, `admit` or `axiom` in the file.
- Controls (`ControlPsi-e2d.lean.txt`, `control-psi-e2d.txt`; exit 1). Both fail semantically:
  1. the covering map claimed injective. The goal left is `w + (m + n i) = w`.
  2. the torus braid isotopy claimed to fix the spiral disk of radius `R`, instead of the corner disk of radius `ε`.
     This is a type mismatch at `‖v‖ ≤ ε`.

## Proved

- **The torus.** `Tor = AddCircle 1 × AddCircle 1` with the covering `π z = (Re z, Im z) mod ℤ²`.
  - `isOpenQuotientMap_π` and `π_surjective`.
  - `π_eq_π_iff`: `π z = π w` iff `z - w ∈ ℤ + ℤ i`.
- **Descent.**
  - `Compat f` means that `f` maps lattice cosets into lattice cosets.
  - `descend f` satisfies `descend_π`, and it is continuous when `f` is (`continuous_descend`). Jointly continuous
    families descend to jointly continuous families (`continuous_descend_family`).
  - `descendHomeo`: a compatible homeomorphism with a compatible inverse descends to a homeomorphism of the torus.
  - `Compat.symm_of_add`: if `f` moves the lattice by a bijection, its inverse is compatible.
- **Isotopy algebra.**
  - `PlaneIso.comp`, `symm`, `reparam`, `const` build new plane isotopies.
  - `TorIso` is the torus analogue. `PlaneIso.descend` maps a compatible plane isotopy to a torus isotopy, with
    `descend_π`.
- **`braidTor`.** This is the braid isotopy of receipt 62 on the torus. It runs from `T_a T_b T_a` to `T_b T_a T_b`.
  - `braidTor_fix_corner`: every one of its maps fixes the closed corner disk of radius `ε` pointwise.

## Not claimed

The chart from the target floor surface, `Z`, the normalized pants map, the window map, E2, ψ.
