# Compile and axiom receipt 56 — the library capped compression at radius ρ, read in the plane (E1.3c, model part)

- Same task. Builds on receipts 53–55.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiPantsModel.lean`, 396 lines, sha256
  `a636d2a0dc648924a5771bf0b0b743a04a92c761e601e815013d816faeeb51e2`. It imports `ActualBoundaryPsiSlabMap` and the library `GeneratorWholeCompressionDisk`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e1j.txt`).
- Owned audit (`AuditPantsModel.lean.txt`): `AUDIT-PANTSMODEL owned declarations=44 nonstandard=0`
  (`audit-psi-e1j.txt`).
- Controls (`ControlPsi-e1j.lean.txt`, `control-psi-e1j.txt`; exit 1). Both fail semantically:
  1. The ribbon claimed above height 1/4, same proof. Linear arithmetic fails, because the true bound is about 0.218.
  2. A round target at a PORT centre (`|c| = 1`) claimed to avoid `N`, same proof. It leaves `False` exactly in the
     cases `c = center`.

## Proved

`Φ := compressionBallFour` is the library homeomorphism of the capped compression at `ρ` onto `closedBall 0 4`.
`capPt b d` is the cap point; `false` is the left edge `x = -ρ` and `true` the right edge `x = +ρ`.

- `Φ_capPt_mem_filledBand`: every cap lies in the filled ribbon disk `N`.
- `Φ_outsideMap`: outside kept points are read literally.
- `Φ_capPt_lowerCap`: on the lower semicircle (the outside part of the band edge), the cap is the literal ribbon
  edge `γ(t, ±ρ)`.
- `capPt_ne`: the two caps are disjoint (through the filled space).
- `circle_cases`: every boundary point is on the upper semicircle (glued to the local piece) or on the lower one.
- **`exists_cap_near_edge`**: near the arch top `t = 1/2`, strip points strictly inside the edge of side `b` are
  images of INTERIOR points of cap `b`.
  - This uses the library central disk: near the outside edge point only cap `b` is present, because the local piece
    is glued along the upper semicircles only.
- **`exists_not_mem_beyond_edge`**: just beyond the edge, near the arch top, the ribbon chart is outside `N`. The
  proof uses ribbon injectivity, and the fact that the ports are far from the arch top.
- `ribbon_im_gt`: `Im γ > 1/5` on the strip.
- `dist_filledBand_round`: the doubled round targets `closedBall(±3/8, 6/256)` avoid `N`.

## Not claimed

The assembly: transport to the Schoenflies plane, straightening, `reflections_ne`, the choice of `rN`, and `Λ`.
