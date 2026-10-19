# Handoff — CL-ACTUAL-FILLED-CUT-BALL-BOUNDARY complete (Claude, receipts 44–45)

- **Proof SHA (final source): `c55108cc5`** on `agent/claude`. Earlier commits in this packet:
  - checkpoint 1 `b29ba10c7` (receipt 44);
  - CP2 `532c57668`;
  - control rerun `6c2215e16`;
  - ACK `b25633823`.
- File: `research/git_claude/shrinking/ActualFilledCutBallBoundary.lean`, 1027 lines, sha256 `e7112e21…5f6622`.
  Receipt: `actual-signed-coface-build/RECEIPT-45.md`.
  - Official Lean 4.35.0, exit 0, with no warnings.
  - The full audit covers 94 owned declarations, all standard (`nonstandard=0`); there are 17 standard terminal
    queries.
  - The CP1 control (base circle) and the CP2 control (closed tube) are both rejected on the final source.
- **Fixed boundary.** The fixed boundary is the preimage of the literal bidisk boundary `{‖u‖ = 2 ∨ ‖v‖ = r}`
  under the existing `SingleKinkCancellation.cancellation`, on the actual `RestrictedFilled`, with
  `r = tubeRadius`.
  - `homeomorph_mem_bidiskBoundary_iff` (bidisks of any radii, IOD through the existing transfer) gives
    `finitePair_mem_boundary_iff`.
  - That lemma links the fixed `finitePair` and `filledToSingle` boundaries by a proved equality.
- **CP1.**
  - `cell_mem_filledBoundary_iff` / `cell_mem_actualBoundary_iff`: every closed child point `(z, w)`, seam and
    corner included, is on the boundary iff `‖w‖ = r`. This is the existing `rfl` cell formula; the old interior
    IOD argument is not reproved.
  - `childPoint_mem_boundary_iff`: the marked-pair form for the WHOLE `CompactHandle 0`, extending the unglued-only
    lemma.
- **CP2.** `lower_mem_filledBoundary_iff` / `lower_mem_actualBoundary_iff` is the brief's exact three-condition law
  for every `x : closedBall (0 : E4) 1`:
  - on the sphere;
  - every foot through `x` has `p ∈ CocoreBall.boundarySet`;
  - off the OPEN sub-tube `‖w‖ < r`, for all phases, both endpoints included.

  The proof uses:
  - the chart criterion `not_mem_filledBoundary_iff_of_chart`;
  - the cut-ball chart off the feet and the closed sub-tube;
  - the uncut outside chart at the feet;
  - the gluing of sub-tube points to CP1 cells, keeping the phase `3/4 + t` and the parameter `w`.

  `filledBoundary_eq_union` then gives the whole boundary as an explicit union of those folded cut-ball points and
  the coface cells. Non-vacuity holds both ways (`cell_corner_mem`, `cell_center_not_mem`,
  `lowerPoint_center_not_mem`, `lowerPoint_foot_end_mem`).
- **CP3 bridge.** `framedFaceStatement_of_filledBoundary` (with converse): `FramedFaceStatement (actualCoface s) T`
  is equivalent to a homeomorphism `ψ : actualBoundary s ≃ₜ BoundarySphere 1` with
  `ψ (filledToSingle (outerIn a)) = parentOuter a` and
  `ψ (filledToSingle (childPoint 0 (cofaceParam 0 a))) = T a`. `ψ` is a named later input, not built.
- **Exact remaining geometry (next producer, for root's choice).** Construct ψ, preferably as an explicit
  continuous bijection `BoundarySphere 1 → actualBoundary s` (compact to T2, so a homeomorphism) with:
  - outer torus: `parentOuter a ↦ filledToSingle (outerIn a)`. In cut-ball terms, receipt 41's
    `ballFold_actualCorrected` makes this `lowerPoint (ballPoint …)`.
  - coface: `T a ↦` the child coface cell.

  Here `T` is the corrected zero-framed `tubeChart` target. The domain side is now completely explicit: roofs and
  feet (receipts 41–42), the tube (receipt 43), and this boundary law. The identification itself must implicitly
  realize the Whitehead-link component exchange (P standard, coface patterned). It is the large remaining step and is
  not claimed.
- Not claimed: ψ, framed CP2, cancellation standardness, Whitney, DET, global proper product, Poincaré. No
  completion percentage change.
