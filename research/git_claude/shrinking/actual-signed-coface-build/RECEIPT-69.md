# Compile and axiom receipt 69 — E2.7b–d: the strip in Hopf coordinates; the outside kept region is two Jordan cells

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipt 68. Design: `E2-SOURCE-CHART-DESIGN.md` (`86a9eac07`), steps 2
  and 4.
- Sources (`research/git_claude/shrinking/`):
  - `ActualBoundaryPsiStripH.lean`, 111 lines, sha256 `502f7bc8adc13327f006e9ec3202feb9bf05a43bfc5e80c0bd6ca95fec1b6081`;
  - `ActualBoundaryPsiOutsideArcs.lean`, 618 lines, sha256 `9fb0b31536f561ebd2db6e53d531cf0d3caf55250356765276f80f3609038b85`;
  - `ActualBoundaryPsiOutsideCells.lean`, 1135 lines, sha256 `d1846192f6ce36a1183378c30556d53da69ecd67c1cf3b847f4fa89650a90bb9`.
- The new imports are library modules only: DG `PlanarJordan.Crosscut` and `RegionRecognition`; FC
  `GeneratorFilledBandBoundary` and `GeneratorLocalCutBoundary`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log for all three (`compile-psi-e2k-*.txt`).
- Owned audit (`AuditOutsideCells.lean.txt`): `AUDIT-OUTSIDECELLS owned declarations=294 nonstandard=0`
  (`audit-psi-e2k.txt`). Only `propext`, `Classical.choice`, `Quot.sound`.
- Controls (`ControlPsi-e2k.lean.txt`, `control-psi-e2k.txt`; exit 1). All three fail semantically:
  1. The strip is claimed to cross the Hopf annulus at the meridian angle `π/2 - x/2`. The goal left is
     `π/2 + x/2 = π/2 - x/2`.
  2. The two arcs of port `+1` are claimed to meet at `3/4`. The goal is reduced to `False` (`5/4 ≠ 3/4`).
  3. The library outside kept region is claimed to be the upper cell alone. The goal left is
     `closure (inside Lup) ∪ closure (inside Ldn) = closure (inside Lup)`.

## Proved

- **The strip in Hopf coordinates** (`StripH`).
  - `baseHomeomorph_strip` and `pageChart_hopf`: before the negative bend, the page strip on the local arc is
    `pageChart (t/2, x) = annulusPage (sigA t, e^{i(π/2 + x/2)})`. This holds always for `s = false`, and while
    `x/2 ≤ sigA t` for `s = true`.
  - Here `sigA t = gap(1-2t)` for `s = false` and `gap - t(π+2gap)` for `s = true`. The strip crosses the
    Hopf annulus radially.
- **The cut arcs** (`OutsideArcs`).
  - Explicit arcs in the library plane:
    - the semicircles of radius `3`;
    - the cuts `κ_R = [5/4, 3]`, `κ_L = [-3, -5/4]`;
    - the four sub-arcs of the two library long port arcs, each split at `±5/4`.
  - Every pairwise meet is computed. The four ribbon attachment points are identified exactly with the arc endpoints
    (`edge_false_zero`, …, via the library `edge_eq_longArc_iff`).
- **The two cells** (`OutsideCells`).
  - The five Jordan curves `D3`, `L2`, `Lup`, `Ldn`, `Cn`.
  - Two applications of the general DG crosscut theorem (`PlanarJordan.closed_crosscut_regions`): the crosscut
    `P1 = κ_R ∪ Aup ∪ κ_L` of `D3`, then `Adn` of `L2`. The second hypothesis comes from the lower half plane
    lying outside `Lup`, at the witness `1 - i/4`.
  - `Cn_eq_contour`: our contour IS the library contour.
  - **`outside_region_eq`**: `repr '' (closedBall 0 3 \ interior filledBand) = closure (inside Lup) ∪ closure
    (inside Ldn)`. This is the library outside kept region (`range_keptPlane`) as two closed Jordan cells.
  - **`cells_inter`**: the two cells meet exactly in the cuts `κ_R ∪ κ_L`.
  - So the outside part of the source chart `A` needs only two disk Schoenflies maps, with no annulus orientation
    argument.

## Not claimed

The cell maps and the target cells, the chart `A`, `Λ_n`, the isotopy, the window, E2, CP2, ψ.
