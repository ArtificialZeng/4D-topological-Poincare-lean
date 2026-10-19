# Compile and axiom receipt 45 — ActualFilledCutBallBoundary.lean, complete (CP1, CP2, CP3 bridge)

- Dispatch `0ac2fa616` (CL-ACTUAL-FILLED-CUT-BALL-BOUNDARY); ACK `b25633823`; checkpoint 1 `b29ba10c7`
  (receipt 44). This receipt supersedes receipt 44 for the final source.
- Source: `research/git_claude/shrinking/ActualFilledCutBallBoundary.lean`, 1027 lines, sha256
  `e7112e21ea8c3023ddb3d6847328760447be4c084b3758d94c4955b5fc6f5622`.
  - Imports: own `ActualCutGeneratorBallTube` (receipt 43) and `ActualSignedCoface` (receipts 32–34, 37).
  - Original objects are used unchanged: `SingleKinkCancellation.RestrictedFilled`/`cancellation`,
    `FiniteSingleCancellation.tubeRadius`/`filledToSingle`, the original parent and child inclusions.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, with no errors and no
  warnings. `compile-filledboundary.txt` holds 17 terminal queries, all `[propext, Classical.choice, Quot.sound]`.
- **Full owned audit:** `AuditFilledBoundary.lean.txt` runs `Lean.collectAxioms` on every namespace constant,
  generated ones included: `AUDIT declarations=94 nonstandard=0` (`audit-filledboundary.txt`).
- Grep for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` and `choose` finds nothing.
- **Controls, both rejected (exit 1, `sorryAx` in dependents):**
  - `ControlFilledBoundary-cp1.lean.txt`: the CP1 child boundary is claimed to be the base circle `‖z‖ = 1`.
  - `ControlFilledBoundary-cp2.lean.txt`: CP2 is claimed to remove the CLOSED sub-tube `‖w‖ ≤ r`. This is false,
    since corner points are on the boundary.

## Proved

- **Fixed boundary, invariance, link** (as in receipt 44):
  - `filledBoundary := cancellation⁻¹' {‖u‖ = 2 ∨ ‖v‖ = r}`;
  - `homeomorph_mem_bidiskBoundary_iff` for bidisks of any radii;
  - `finitePair_mem_boundary_iff`, linking the fixed `finitePair` and `filledToSingle` boundaries by a proved
    equality.
- **CP3 bridge:** `framedFaceStatement_of_filledBoundary` and its converse. `FramedFaceStatement (actualCoface s) T`
  is equivalent to a homeomorphism `ψ` of `actualBoundary s` onto `BoundarySphere 1` that preserves the whole outer
  torus and sends the whole coface to `T`. `ψ` is not constructed.
- **CP1:**
  - `cell_mem_filledBoundary_iff`: every closed child point `(z, w)`, seam and corner included, is on the fixed
    boundary iff `‖w‖ = r`;
  - `childPoint_mem_boundary_iff`: the marked-pair form for the whole `CompactHandle 0`;
  - `cell_mem_actualBoundary_iff`: the same at `r = tubeRadius`.
- **CP2:** `lower_mem_filledBoundary_iff` (and `lower_mem_actualBoundary_iff` at `tubeRadius`). For EVERY
  `x : closedBall (0 : E4) 1`, `adjunctionLower (ballFold x)` is on the fixed boundary iff ALL of:
  - `‖x‖ = 1`;
  - every foot through `x` has `p ∈ CocoreBall.boundarySet`;
  - `x ≠ explicitTubePoint t w` whenever `‖w‖ < r`, for all phases `t` including both endpoints.

  The method:
  - `not_mem_filledBoundary_iff_of_chart`: an open-embedding chart plus coordinates decides the fixed boundary by
    IOD.
  - The cut-ball chart covers points off both feet and off the closed sub-tube (`lowerPoint_mem_iff_of_off`).
  - The uncut outside chart covers the folded feet (`lowerPoint_ballCocore_mem_iff`).
  - Sub-tube points are attached child points with the same phase `3/4 + t` and parameter `w`
    (`lowerPoint_ballTube`), so CP1 applies.
  - Fold-fibre bookkeeping comes from `CutParentBall.ballFold_eq_iff` and `ballTube_mem_ballCocore_iff`.
    `tubeCutDisk` lies on the co-core boundary (`middleCocore_normal`).
- **Whole set:** `filledBoundary_eq_union`: the fixed boundary EQUALS the image of the cut-ball points that satisfy
  the CP2 law, together with the coface cells `‖w‖ = r`. Every boundary point is accounted for.
- **Non-vacuity:** both truth values occur.
  - `cell_corner_mem` and `cell_center_not_mem` for CP1.
  - `lowerPoint_center_not_mem` and `lowerPoint_foot_end_mem` for CP2. The second is the foot end centre `(3, 0)`
    on the outer torus.

## Not claimed

The S³ identification `ψ`, framed CP2, cancellation standardness, Whitney, DET, global proper product, Poincaré.
