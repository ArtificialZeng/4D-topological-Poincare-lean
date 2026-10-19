# Compile and axiom receipt 49 — ActualBoundaryPsiSmallE1.lean, E1.2 step 1 (small boundary vs library compression)

- Same task. Uses root's radius consumer `b9979d321` and the Codex transport `61d69555` (ACK `acae85cb5`). The final
  ψ will be `(actualSmallBoundaryHomeomorph s).trans ψ_small`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSmallE1.lean`,      191 lines, sha256 `52bf18e73b9bf7143d5fee570af7aae0ca9b0812d7da121347a84940f7efb615`. Imports
  `SmallBoundaryParameters` (Codex objects) and `ActualBoundaryPsiSlab`.
- Compiler: official Lean 4.35.0 via `compile-small.sh`. My objects come first, then the Codex transport objects, then
  the existing environment. Exit 0, no errors, no warnings (`compile-psi-e1c.txt`).
- Owned audit (`AuditSmallE1.lean.txt`): `AUDIT-SMALLE1 owned declarations=18 nonstandard=0` (`audit-psi-e1c.txt`).
- Controls (`ControlPsi-e1c.lean.txt`, `control-psi-e1c.txt`; exit 1):
  1. Cap incidence claimed at `cos u = 0`. It fails, with residual `ρ sin u = 0` from `cos u = 0`.
  2. The marking correction with the opposite sign. It fails, with both cases reducing to `False`.

## Proved (at `ρ = smallRadius (tubeRadius (sgn s))`, the literal small filled boundary)

- `rho_pos`, `rho_protected`, `rho_lt_ribbon`: `ρ < GeneratorOutsideRibbon.radius`.
- `smallCoface_edge_plumbing`: on `‖a.2‖ = 2`, the small coface point (`smallSourceCoface`) IS
  `adjunctionLower (restrictedTube ρ (θ, ρ e^{iu}))`, at the loop angle read from `a.2/2`.
- **`smallCoface_edge_mem_surfaceSet_iff`**: that tube point lies on the LIBRARY Seifert surface `surfaceSet` iff
  `sin u = 0`. So exactly the two caps `u = 0, π` meet the library compression surface, at every loop angle.
- `smallTube_first/last_quarter`: the outside plumbing point at outside time `1/2 - 2t` or `5/2 - 2t`.
- **`smallCoface_edge_normal`**: its normal is `normalRadius · surfacePhase(base) · e^{i ρ sin u}`, with the library
  `surfacePhase`. So the collar's Seifert phase is `ρ sin u`.
- **`sourceOuter_normal_surfacePhase`**: the corrected parent point has plumbing normal `surfacePhase(q) · a.2`. So its
  Seifert phase is `a.2`, which on the rim is the target angle `arg a.2` of `parentOuter a`.
  - Uses `correction (sgn s) = if s then 2 else -2`, matching `surfacePhase_outer`.
  - Uses `phaseCoordinate (circleCoordinate 1 a.1) = phase q`.

## Not claimed

The source slab parametrization, the slab map, rN, E2, the gluing, ψ.
