# CL-RESUME-C3-NEGATIVE-CORNER: report

## Header

- Contract: integration `8b1da6ff5`.
- Commits: ACK `66e1292e0`; first-target freeze `e341f3d8c` and proof `2b52ee439`; main-target freeze `cb520a6ce`; main proof in this commit.
- Owner: Claude-Q alone; no sub-models, no other scopes, no whole-project reread.
- Source: Freedman 1982, printed pp. 385 and 388. These formulas certify THIS project's specified producer; they are not a quote from the paper.

## First target: the ORIGINAL negative local coordinates (PROVED)

`negativeLocalTarget_holds` proves the contract's proposed formula, unchanged: for every `0 < r < 1/4`,
`localCoordinates true (radialLongitudinal true r, 0, 0) = if r ≤ 1/8 then (0, 3π/2+r-1/8, 3π/2+r-1/8) else (1/8-r, 3π/2, 3π/2)`.
It also includes the two-sided witnesses at `r = 1/16` and `r = 3/16`.

The route:
- `localCoordinates_true_axis`: for every `L`, `localCoordinates true (L, 0, 0) = ((graph L - L)/2, (graph L + L)/2, (graph L + L)/2)`. The weight term vanishes with zero third coordinate.
- Then the ORIGINAL `graph_middle` (`π/2 ≤ L ≤ 3π/2`) and `graph_right` (`3π/2 ≤ L`), used unchanged.
- No counter-calculation arose; the hand check before the freeze agreed.

## Main target: the SAME `thirdCoreTrack`, actual ambient readout (PROVED)

`negativeCornerTarget_holds` proves the statement for every original `T`, `w` with sign `true`, every `t : I` and every `0 < r < 1/4`. There is a patch point `p` with:
- the SAME `thirdCoreTrack T w t (radialSource m true-sign r) = blockIn T 1 v (localInclusion p)`;
- `closedRealization p` equal to the contract's formula, where `ρ = (1-t)/8` and `s = 3π/2 + r - 1/8`:
  - `r ≤ 1/8`: `(ρ e^{is}, ρ e^{is})`;
  - `r > 1/8`: `(ρ e^{i3π/2}, (ρ + (1+t)(r-1/8)) e^{i3π/2})`.

The route is root's own chain (`2d055245d`):
1. **Local time.** `radialLocalTime true r = (π + r)/(π + 1/4)`, in `[0, 1]` on the whole interval.
2. **Core circle and attach map.** The ORIGINAL core circle `polarMap ∘ localCoordinates`, via the first target, gives `negStart r`. Then `explicitAttach_core_eq_block` gives the ORIGINAL attach map.
3. **SDR.** The actual SDR `homotopyFun_local` / `localHomotopy` / `homotopyAmbient C` (`C = 2`):
   - left: both norms are `1/8`, so both coefficients are `0` and the homotopy is `(1-t)·z`;
   - right: the coefficients are `(0, 2(r-1/8)/r)`, which needs `r ≤ 1/4`.

**Notation adjustment (logged in FREEZE).** `p : LocalPatch true` is written as `LocalPatch (T.sign 1 v j)` under the hypothesis `= true`. This is forced by the dependent `localInclusion` type, and it is the convention of the positive target `7dddb35fb`.

## The one-sided geometric change (semantic red line)

- **Left branch** (`r ≤ 1/8`). The two radii are EQUAL (`ρ = (1-t)/8`) and both angles MOVE together with `r`. The point moves along the diagonal circle `(ρ e^{is}, ρ e^{is})`. This is NOT the positive radial plane.
- **Right branch** (`r > 1/8`). The angles are FIXED at `3π/2` and only the second radius moves.
- **Hand computation, NOT Lean-verified in this packet.** At fixed `t < 1` and `r = 1/8`, the one-sided `r`-velocities are `(ρ, ρ)` from the left (`d/dr e^{is} = i e^{is}`, and `i·(-i) = 1` at `s = 3π/2`) and `(0, -(1+t) i)` from the right. These are not parallel.
- **What is NOT claimed.**
  - The positive radius homeomorphism (Codex-3) is not claimed to resolve this corner.
  - No universal no-go.
  - No claim that global smoothing is mathematically open or closed.
  - Root consumes the exact formula for the image smoothing and regularization.
- These local formulas do NOT establish Whitney disks, DET or a global immersion.

## Receipts

All receipts: Lean 4.35, environment `d53e8f1f2e96…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| NegativeLocalTarget-001 (frozen) | 0 | 8ffdddde2930 | 26cdfeb3247e | 3.82 GB |
| NegativeLocal-001 | 0 | 4e84eeef5f51 | 91c183b2672b | 3.85 GB |
| NegativeCornerTarget-001 (frozen) | 0 | 0d31578f9ada | 6e9ca4a53d45 | 3.84 GB |
| NegativeCorner-001 | 0 | c179c5b6db26 | b6a5a7a0ff26 | 3.88 GB |
| AuditNegativeCorner-001 | 0 | c1241dda00d2 | 8ffc97375850 | 4.27 GB |

- **Gate.** ALL47 (7 + 4 + 7 + 27 + 2, 19 of them generated); std3; owned and transitive safety; closure 38517. Both targets are SUPPLIED twice with the exact frozen types.
- **USES (14 original suppliers).**
  - Coordinates: `localCoordinates`, `graph_middle`, `graph_right`, `polarMap`, `radialLongitudinal`, `radialSource`.
  - Track and attach map: `thirdCoreTrack`, `explicitAttach_core_eq_block`, `coreCircle_apply`, `periodicFamily_interval`.
  - SDR: `homotopyFun_local`, `localHomotopy`, `homotopyAmbient`, `coefficient`.
- **Pins.** Root radial oleans equal their receipts; the base-library modules are recorded by hash (`SUPPLIER_PINS.json`).
- **Probes.** 7 runs are archived, failures included (`PROBE_PROVENANCE.md`).

## Scope (OPEN)

- The native chart readout for the negative sign is NOT done here; for the positive sign it was `2c259e34e`.
- The image smoothing and regularization of the negative corner (root), the global source atlas and the seams.
- Whitney disks, DET, and the full original theorem.
