# Compile and axiom receipt 54 — planar two-hole straightening (E1.3c, planar part)

- Same task. A generic planar result for the pants map `Λ` of receipt 53. It uses library topology only.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiPlanar.lean`, 347 lines, sha256
  `cedd57099c7ac8fdd17ba06b5b6d10685182e9ae3ced3e5caa78e246da4e3bbb`. Namespace `Poincare4D.PlanarStraighten`.
- **Build environment.** `compile-small2.sh` is `compile-small.sh` plus a local DifferentialGeometry overlay
  (`dg-overlay/`, git-ignored).
  - The overlay holds symlinks to every stable435 DG `.olean`.
  - It also holds the 33 DG library modules that the stable435 build lacks, compiled locally from the SAME stable435
    sources with the lakefile options (`autoImplicit=false`, `maxSynthPendingDepth=3`). Module list:
    `dg-overlay-modules.txt`; source hashes: `dg-overlay-sources.sha256.txt`; script: `build-dg-overlay.sh`.
  - All 33 compiled with exit 0.
  - No shared build directory was written.
- Official Lean 4.35.0 compile: exit 0, empty log (`compile-psi-e1h.txt`).
- Owned audit (`AuditPlanar.lean.txt`): `AUDIT-PLANAR owned declarations=27 nonstandard=0` (`audit-psi-e1h.txt`).
- Controls (`ControlPsi-e1h.lean.txt`, `control-psi-e1h.txt`; exit 1). Both fail semantically:
  1. The inverse affine map claimed with `r` for `r⁻¹`, same proof. It leaves `z = c + (r·r)•(z - c)`.
  2. The round image claimed with the doubled radius. It leaves `closedBall c r = closedBall c (2r)`.

## Proved

- Round disks, through the affine homeomorphism `w ↦ c + r•w`:
  - `isJordanCurve_sphere`, `closure_inside_sphere`, `inside_sphere`;
  - embedded disks: `frontier_range`, `closure_inside_frontier_range`.
- `isPreconnected_ball_sdiff`: an open round disk minus a closed Jordan disk inside it is connected. This is proved
  from the library Jordan annulus theorem.
- **`exists_straighten`**: an embedded closed disk inside a connected open `U` is moved onto `closedBall c r` by a
  plane homeomorphism that is the identity off `U`. Its boundary parametrization becomes `c + r•L x`, with `L` the
  identity or the planar reflection.
  - Ingredients: `Homeomorph.exists_image_closed_region_eqOn_compl` and
    `exists_supported_homeomorph_sphere_or_reflection`.
- **`exists_straighten_two`**: two disjoint embedded closed disks in `ball 0 R` are moved onto two prescribed
  disjoint round disks by ONE homeomorphism that is the identity off `ball 0 R`, each boundary up to its own
  reflection `L₁`, `L₂`.

## Not claimed

- **Which reflections occur.** That is the orientation step: the local-degree boundary-trace argument at the arch
  top, which should give `L₁ ≠ L₂`, i.e. one `rN` for both holes.
- The compression-model interface, the pants map `Λ` itself, and everything after it.
