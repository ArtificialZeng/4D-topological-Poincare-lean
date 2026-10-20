# Compile and axiom receipt 58 — E1.4: the big slab lies on the small filled boundary

- Same task. Builds on receipts 53–57.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSlabBoundary.lean`, 106 lines, sha256
  `953a644bbe616f0a33db556dd948cf4dcb271e78d9ae0f75de61ab127709c54d`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e1l.txt`).
- Owned audit (`AuditSlabBoundary.lean.txt`): `AUDIT-SLABBOUNDARY owned declarations=3 nonstandard=0`
  (`audit-psi-e1l.txt`).
- Controls (`ControlPsi-e1l.lean.txt`, `control-psi-e1l.txt`; exit 1). Both fail semantically, at linear
  arithmetic:
  1. A tube point at half the attaching radius claimed on the filled boundary.
  2. Only the half tube excluded, then used to force `‖w‖ = ρ`.

## Proved

- **`lower_mem_radiusBoundary`**: every plumbing boundary point off the OPEN `ρ`-tube lies on
  `radiusBoundary s` at `ρ = smallRadius(tubeRadius)`. The proof takes a cut-ball preimage and splits into cases:
  - a closed sub-tube point is a cell point with `‖w‖ = ρ` (`lowerPoint_ballTube_mem_iff`);
  - a foot point has its co-core parameter on the co-core boundary (`lowerPoint_ballCocore_mem_iff` and the
    library `cocore_mem_boundary_iff`);
  - every other point is on the sphere (`lowerPoint_mem_iff_of_off` and the library `cutBall_boundary_iff`).
- **`slabPoint_mem_radiusBoundary`**: the big slab lies on `radiusBoundary`, by `slabMap_not_tube` (receipt 51)
  and `PantsMap.mem_kept`.

## Not claimed

- The exact slab image, needed for the bijection in CP2.
- E2, the gluing, ψ.
