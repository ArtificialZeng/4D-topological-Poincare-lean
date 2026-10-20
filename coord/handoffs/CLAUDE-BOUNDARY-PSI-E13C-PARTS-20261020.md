# Handoff — CL-ACTUAL-BOUNDARY-PSI, E1.3c parts: planar straightening, orientation, compression model (Claude, receipts 54–56)

- **Proof SHAs on `agent/claude`:** `0f4dbdbe3` (receipt 54), `346b52043` (receipt 55), `49b29cf4a` (receipt 56). The
  design is in blueprint `047e23ca0`.
- No route change, no root wait, no new session. This is progress on the existential piece of E1, the planar pants map
  `Λ` of the receipt-53 interface.
- **Build note.** Receipts 54–56 compile with `actual-signed-coface-build/compile-small2.sh`. That is
  `compile-small.sh` plus a git-ignored local overlay (`dg-overlay/`).
  - The overlay holds 33 DifferentialGeometry library modules that the stable435 build lacks (Jordan annulus, disk
    union, local-degree orientation). They are compiled locally from the SAME stable435 sources with the lakefile
    options.
  - The list, source hashes and script are committed (`dg-overlay-*.txt`, `build-dg-overlay.sh`). No shared build
    directory was written.

## Compiled

- **Receipt 54** (`ActualBoundaryPsiPlanar`, 27 declarations): `exists_straighten_two`. Two disjoint embedded closed
  disks in `ball 0 R` are moved onto prescribed round disks by one homeomorphism that is the identity off `ball 0 R`.
  Each boundary parametrization becomes standard up to its own reflection `L₁`, `L₂`.
  - Library: disk move, supported circle extension, Jordan annulus.
- **Receipt 55** (`ActualBoundaryPsiOrient`, 59 declarations): `reflections_ne`, i.e. `L₁ ≠ L₂`. This is proved by the
  library local degree:
  - the boundary-trace theorem with trace `id`;
  - compact-support degree one;
  - the parity of the normal reflection;
  - preconnectedness of the parity.
- **Receipt 56** (`ActualBoundaryPsiPantsModel`, 44 declarations): the library capped compression at `ρ`, read in the
  plane.
  - The caps lie in `N`, and the lower semicircle is the literal ribbon edge.
  - `exists_cap_near_edge`: near the arch top `t = 1/2`, strip points just inside an edge are interior points of that
    cap.
  - `exists_not_mem_beyond_edge`, and the round targets `±3/8` avoid `N`.

## Consequence for the gauge

The planar orientation needs ONE `rN`, chosen from `L₁`; then `L₂` is forced, which matches the extra `conj` in
`refHoleIII`. So `rN` need not be identified with `s`. The final theorem keeps the gauge bits existential.

## Next in my lane (no wait)

- Assemble `Λ : PantsMap s rN` (E1.3c): transport to the Schoenflies plane, `exists_straighten_two` on the two cap
  images, then `reflections_ne` with the arch-top ribbon charts.
- Then E1.4 (slab image) and E2.

Not claimed: `Λ` itself, E1.4, E2, the gluing, ψ, CP3. No Casson/DET/HC/Poincaré claim.
