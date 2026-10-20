# Compile and axiom receipt 94 — CP2.1: the open book of the plumbing boundary and the orbit tiling

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 design `CP2-GLUING-DESIGN.md` (`89b1120f8`), steps OB1–OB3 and OT.
  Builds on receipt 60 (`windowCol`, `floorAt`, `ceilAt`, `pageTau`) and the library phase flow
  (`CassonNormalProduct.boundaryAction`, `physicalAction_hopfProduct`, `parentAction_surface_iff`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiOpenBook.lean`, 225 lines, sha256
  `815d7b963d08af383ae8cf61b517ef051589db7c07cb73f4d2a55168532329f7`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3j-OpenBook.txt`).
- Owned audit (`AuditOpenBook.lean.txt`): `AUDIT-OPENBOOK owned declarations=22 nonstandard=0` (`audit-psi-e3j.txt`).
  `#print axioms` for `openBook` and `orbitTiling`: `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3j.lean.txt`, `control-psi-e3j.txt`; exit 1). All three fail semantically:
  1. Every boundary point is claimed to lie on a page orbit, with no parent region. The parent case
     `x ∈ outerRegion` does not close.
  2. The ceiling height is claimed nonnegative. `linarith` fails from `−ρ ≤ ceilAt`.
  3. One flow turn is claimed to fix every page point. The goal left is `flow (2π, p) = p`.

## Proved

- `outerRegion`: the parent region of the plumbing boundary, the outer solid torus `‖q‖ = 3` of the outside piece.
- **`openBook`**: every plumbing boundary point is on `outerRegion` or equals `boundaryAction (φ, p)` for a page
  point `p`.
  - Outside: `outsideGood = {‖q‖ < 3 ∧ ‖v‖ < nr}`. So off the parent `‖v‖ = nr`, and the point is
    `outsideAction φ` of `(q, nr · sp q)`.
  - Local: `localGood = {‖p₁‖ < nr ∨ ‖p₂‖ < nr}`. So the Hopf product has norm `‖p₁‖ ‖p₂‖ > 0`. The action turns
    it at speed `ε = ±1` with both norms fixed (`physicalAction_hopfProduct`), so the time `ε φ` lands on the
    page.
- `neg_rho_le_ceilAt`: `−ρ ≤ ceilAt`.
- `pageAt p k = flow (2πk, p)`: the page points of the orbit, with `pageTau (pageAt k) = pageAt (k+1)`.
- **`orbitTiling`**: for every page point `p` and phase `φ`, `flow (φ, p)` is one of:
  - a slab-phase point `flow (φ', p')` with `ceilAt p' ≤ φ' ≤ floorAt p'`;
  - a window column point `windowCol (p', t)`.

  The proof takes the greatest `k` with `2πk + ceilAt (pageAt k) ≤ φ`.

## Not claimed

None of the following is proved here:
- the slab tiling over a page point near the tube (ST): that slab-phase points are slab points, tube points or coface
  points;
- the source cover, the target cover, `χ`, CP2 and CP3.
