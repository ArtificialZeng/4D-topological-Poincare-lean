# Compile and axiom receipt 50 — ActualBoundaryPsiSourceSlab.lean, E1.2 step 2 (source phase-slab formulas and seams)

- Same task, small boundary (radius consumer `b9979d321`, Codex `61d69555`). Builds on receipt 49 (`8bf3bc421`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSourceSlab.lean`,      262 lines, sha256 `59d2838f87158f4f00ec2e57d6407c0072221d66f9f6e2cf94a69f767420a4c2`.
- Official Lean 4.35.0 via `compile-small.sh`. Exit 0, no errors, no warnings (`compile-psi-e1d.txt`).
- Owned audit: `AUDIT-SOURCESLAB owned declarations=35 nonstandard=0` (`audit-psi-e1d.txt`).
- Controls (`ControlPsi-e1d.lean.txt`, `control-psi-e1d.txt`; exit 1):
  1. The cap-collar normal claimed with `-i t`. It leaves `… + i t = … - i t`.
  2. The outer stretch claimed to flip `x`. It leaves `x = -x`.

## Proved

- The phase flow is the library's `CassonNormalProduct.boundaryAction` (one continuous action on the whole plumbing
  boundary).
  - `boundaryAction_tube`: on the closed tube chart it is `w ↦ w + i t`, from `boundaryAction_periodicFamily`,
    covering all quarters.
- `tube_mem_surfaceSet_iff`: for `‖w‖ ≤ ρ₁ = 3ρ/2`, the tube chart meets the library Seifert surface exactly in
  `Im w = 0`, on all quarters.
- `rhoOne_lt_ribbon`, `rhoOne_lt_periodic`, `rhoOne_lt_one`: `ρ₁` is inside every explicit-formula range.
- `stretch`, `edgeAt`, with `stretch_outer` (fixes `±ρ₁`), `stretch_edge` (sends `±ρ` to `±√(ρ²-t²)`), and
  `norm_edge_point` (the level-`t` edge point lies on the small tube boundary).
- The slab-point formulas:
  - `slabBand`: the chart point `(θ, stretch t x + i t)`;
  - `slabRest`: `boundaryAction (t, p)`;
  - `slabCap`: the child cell at `ρ e^{i u_b(t)}`;
  - `capAngle_point`: `ρ e^{i u_b(t)} = ±√(ρ²-t²) + i t`.
- Seams:
  - `slabBand_outer`: band = rest at `|x| = ρ₁`.
  - `slab_band_cap_seam`: the folded band point at `|x| = ρ` IS the cap-collar cell over the same loop angle, on the cap
    `b = (0 < x)`, at every level.

## Not claimed

The assembled slab map and its continuity, injectivity and image; the target slab; the disk map; the slab map; rN; E2;
ψ.
