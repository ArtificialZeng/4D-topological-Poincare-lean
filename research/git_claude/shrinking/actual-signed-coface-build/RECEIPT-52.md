# Compile and axiom receipt 52 — the flat target levels and their explicit normalization (E1.3a)

- Same task. Builds on receipt 51 (`570d8f9cf`, tilted source slab).
- Sources:
  - `research/git_claude/shrinking/ActualBoundaryPsiTargetLevels.lean`, 211 lines, sha256
    `341931fc5f56519cb0113dadafac4f12190c08bcb4db1b491548fdf5769af519`. It imports `ActualBoundaryPsiTilted`.
  - `research/git_claude/shrinking/ActualBoundaryPsiTargetNormal.lean`, 749 lines, sha256
    `1383f257e54d82e5b4e483f3fa2573da8db025447ea2daa05b26f95c0a4dc8e3`.
- Official Lean 4.35.0 via `compile-small.sh`. Both files exit 0 with empty logs (`compile-psi-e1f.txt`): no errors and
  no warnings.
- Owned audit over both modules (`AuditTargetNormal.lean.txt`): `AUDIT-TARGETNORMAL owned declarations=143
  nonstandard=0` (`audit-psi-e1f.txt`).
- Controls (`ControlPsi-e1f.lean.txt`, `control-psi-e1f.txt`; exit 1). Both fail semantically:
  1. The arc I longitude claimed to be `vL θ`, with the same proof. It leaves
     `3/16 - θ/4 + π/4 = -3/16 + θ/4 - 5π/4`.
  2. The twist angle claimed with the opposite sign. It leaves `2·epsS·(φ - α) = 0`.

## Proved

**Flat target levels** (`ActualBoundaryPsiTargetLevels`, gauge `rL = true`). On every level `θ ∈ [1/4, 2π - 1/4]`:
- `target_level_classify`: a target coface point has longitude `π - vL θ` (arc I) or `vR θ` (arc III).
- `target_normal_arcI` / `target_normal_arcIII`: both longitudes ARE on the level.
- `target_base_arcI` / `target_base_arcIII`: the exact bases `4·C(±WI θ + wtr·frame·(e^{2i sig}·conj^{rN} z))`.
- `target_hole_arcI` / `target_hole_arcIII`: the distance from the hole centre `±holeI θ` is `4·wtr·‖z‖`.

These are exactly the meridian angles of the tilted source slab of receipt 51.

**Level normalization** (`ActualBoundaryPsiTargetNormal`). `levelNormal θ` is the composite of three explicit steps:
- `innerRot`: rotation by `-arg(4·WI θ)` in the `C`-frame, cut off between radii 2 and 4.
- `holeShear`: a horizontal shear moving `±holeMod θ` rigidly to `±1`. It is bijective via a `16/7`-Lipschitz odd
  profile and strict monotonicity.
- `holeTwist`: rotations about `±1` by `omegaI θ` and `omegaIII θ`.

Its properties:
- jointly continuous (`continuous_levelNormal`), bijective (`levelNormal_bijective`), and the identity for `‖q‖ ≥ 4`
  (`levelNormal_of_far`);
- rigid on each closed hole disk (`levelNormal_near_holeI`, `levelNormal_near_holeIII`);
- **exact level-independent hole normalization** (`levelNormal_arcI`, `levelNormal_arcIII`): every arc I coface base
  goes to `1 + 4·wtr·C(conj^{rN} z)`, and every arc III base to `-1 + 4·wtr·C(conj(conj^{rN} z))`.

So the frame `AI θ`, the zero-framing source twist `2·sig θ` and the connector motion are all absorbed.

## Not claimed

- The planar pants map `Λ₀` from the reference pants to the kept page.
- The slab map and its image, rN, the window E2, the gluing, ψ.
