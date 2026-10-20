# Compile and axiom receipt 96 — CP2.3: the source cover of the small boundary

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 design `CP2-GLUING-DESIGN.md`, step SC. Builds on receipt 45
  (`filledBoundary_eq_union`, `cell_mem_filledBoundary_iff`, `lowerPoint_ballTube`), receipt 94 (`openBook`,
  `orbitTiling`), receipt 95 (`slabPhase_cover`), the library `cutBall_boundary_iff`, and the Codex transport
  (`smallSourceOuter`, `smallSourceCoface`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSourceCover.lean`, 177 lines, sha256
  `9af7560c0eb1f411dd8234bbcddfca7525da02a4c9044b22743c8f16a4b35fa2`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3l-SourceCover.txt`).
- Owned audit (`AuditSourceCover.lean.txt`): `AUDIT-SOURCECOVER owned declarations=6 nonstandard=0`
  (`audit-psi-e3l.txt`). `#print axioms sourceCover`: `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3l.lean.txt`, `control-psi-e3l.txt`; exit 1). All three fail semantically:
  1. The source cover is claimed without the window columns. The window case does not close.
  2. A child cell inside the normal sphere is claimed to be a coface point. `linarith` cannot prove `‖w‖ = ρ` from
     `‖w‖ < ρ`.
  3. The tube-cell identification is claimed outside the closed small tube. `linarith` cannot prove `‖w‖ ≤ ρ`.

## Proved

- `radiusBoundary_cases`: every small-boundary point is a child cell point on the normal sphere, or the lower point of
  a plumbing boundary point. The cases of the receipt-45 cover are:
  - sub-tube points are cells with `‖w‖ = ρ`;
  - foot points have a boundary co-core parameter (`cocore_mem_boundary_iff`);
  - the remaining sphere points fold into the plumbing boundary (`cutBall_boundary_iff`).
- `cell_eq_coface`: a child cell point `(d, w)` with `‖w‖ = ρ` is `smallSourceCoface (arg w, 2d)`.
- `outer_eq_parent`: a lower point of the parent region `‖q‖ = 3` is `smallSourceOuter` of the inverse corrected
  marking.
- `lowerS_tubeAt`: the lower point of a closed tube point is the cell over it.
- **`sourceCover`**: every point of the small boundary is one of:
  - a parent point `smallSourceOuter a`;
  - a coface point `smallSourceCoface a`;
  - a slab point `lower (slabMap θ k)` with `θ ∈ levelRange` and `k` kept;
  - a window column point `lower (windowCol q)`.

  The proof runs `openBook`, `orbitTiling` and `slabPhase_cover`. Open-tube points are not on the small boundary.

This is the surjectivity half of CP2.

## Not claimed

None of the following is proved here:
- the slab points written as `slabPoint Λ_n θ q` (surjectivity of `Λ_n` onto the kept page);
- the target cover, `χ`, injectivity across pieces;
- CP2 and CP3.
