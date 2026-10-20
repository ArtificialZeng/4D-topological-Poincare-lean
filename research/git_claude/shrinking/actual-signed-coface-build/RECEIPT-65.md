# Compile and axiom receipt 65 — E2.5: the chart of the actual target floor surface onto the torus model

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipt 64. Route: `E2-TORUS-ROUTE.md`, step 2.
- Sources (official Lean 4.35.0 via `compile-small2.sh`; all exit 0 with empty logs `compile-psi-e2g-*.txt`):

  | module | lines | sha256 |
  |---|---|---|
  | `ActualBoundaryPsiTorusChartQuad.lean` | 467 | `9c01919a43ea500f176d0e53594152cfe290ff78b11012f9dcc74043fe066488` |
  | `ActualBoundaryPsiTorusChartFloor.lean` | 559 | `c076091dd50efcede3fb8bae1cf43473ad7b84cd00a4fafc5ccba711a1d1bade` |
  | `ActualBoundaryPsiTorusChartBand.lean` | 445 | `0ecea5fe625b55bf3ce3c7bbd77b18c87e401c41f511991a6d6314b5a78874a2` |
  | `ActualBoundaryPsiTorusChartSurf.lean` | 375 | `6abbfe8925c81824bb7872244c46f248addf6b56fc58c0387f480a0511916e6c` |

  The last module imports the library Whitehead tube chart (`WhiteheadSpanningDiskTube`).
- Owned audit (`AuditTorusSurf.lean.txt`): `AUDIT-TORUSSURF owned declarations=304 nonstandard=0`
  (`audit-psi-e2g.txt`).
  - Only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `admit` or `axiom` in these files.
- Controls (`ControlPsi-e2g.lean.txt`, `control-psi-e2g.txt`; exit 1). Both fail semantically:
  1. The hole III circle is claimed to be on the hole I edge of the band. The goal left is
     `(↑(3/4), _) = (↑(1/4), _)`.
  2. The band is claimed to touch the floor level at the hook apex `σ = cA`. `nlinarith` fails, because the apex is at
     level `2π + 15/128 + …`, not `2π - 1/4`.

## Proved

- **The chart is in the actual floor coordinates.**
  - At `θF` we have `kapS = 1`, `AI = 0` and `connArg = 0`, so the floor page is exactly `refPants`.
  - The plane traces are the axes: `a1`, `c1` on the real axis and `a2` on the imaginary axis.
- **`quadHomeo : pageQ ≃ₜ liftQ`** (Quad). The first quadrant of the page goes onto `[0, 1/4] × [-1/2, 0]` minus the
  corner disk. It is glued from three pieces:
  - the ring inversion `1/(5q)`;
  - the collar lift `collarX ρ - iα/2π`;
  - the receipt 64 Schoenflies cell.

  All seams are proved, together with injectivity and the image.
- **The global page chart `floorChart`** (Floor).
  - The four quadrants are related by `refl a b ∈ {id, conj, -conj, -id}`. The axis-trace lemmas and their converses
    are proved.
  - `continuousOn_floorChart`, `injOn_floorChart` (a uniform cross-quadrant argument), and
    `image_floorChart = π '' Lpage`.
- **The band chart and the hole matching** (Band).
  - The band chart is `bandChart c (σ, ζ) = (bandX σ, angCls (C ζ))`. It is continuous and injective, with image
    `π '' {1/4 ≤ X ≤ 3/4}`.
  - The angle-class algebra is `angCls_neg`, `angCls_conj` and `angCls_real_mul`.
  - **`floorChart_ring`, `floorChart_collarI`, `floorChart_collarIII`.** On the ring and on both hole collars the floor
    chart IS the explicit chart, which is what `Σ` will be computed with.
  - **`floorChart_holeI`, `floorChart_holeIII`.** On both hole circles the page chart equals the band chart.
  - `seam_page_band`: the two images meet exactly along the two hole circles.
- **The floor surface** (Surf).
  - `floorSurf c = ({θF} × floorPage) ∪ bandPt c '' Bpar` is in window coordinates `(ϑ, q)`.
  - The band points come from the library `tubeChart`: the base is `4 C (tubeChart (σ, ζ)).2`, and the level
    `bandLev` is identified with the tube-chart level (`tubeChart_band_fst`).
  - `injOn_bandPt` follows from `tubeChart.injOn`.
  - `bandPt_sI`, `bandPt_sIII`: the floor crossings are exactly the hole points.
  - `bandLev_eq_thF`: there are no other floor-level band points.
  - **`floorSurfHomeo c : floorSurf c ≃ₜ torSurf`**, with `torSurf = π '' Lpage ∪ π '' Lband`. It is `floorChart` on the
    page and `bandChart` on the band.

## Not claimed

- The identification of the window coordinates with the actual target `BoundarySphere 1`.
- `Z`, the normalized pants map, the isotopy `Z ≃ T_ref`, the target cells, the window map, E2, ψ.
