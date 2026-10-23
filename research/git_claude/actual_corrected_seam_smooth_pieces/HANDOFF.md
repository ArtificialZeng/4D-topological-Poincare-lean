# HANDOFF — CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES

Status: **DONE (author-compiled).**
- ACK `fef929640`, freeze `a783cd097`, proof `ad9765a2d`; this handoff commit follows.
- Accepted gate: Gate-001, ALL40, std3, `@exactRaw`, zero warnings.
- Spec correction, proved in the frozen target: the outside time is `2 − 2t`. The literal `2t − 1` fails at
  `(1/2, 0)`.

## Consumer API (module `CorrectedSeamSmoothPieces`, namespace `Poincare4D.ActualCorrectedSeamSmoothPiecesProof`)

- Frozen (`ActualCorrectedSeamSmoothPiecesNext`): `D`, `scaled`, `firstHalf` (the contract's `A`), `outsideF`,
  `outsideF_literal`, `piece`, `physicalMap`, `seamPoint` (the original `a(t,w)`), and
  `correctedSeamSmoothPiecesTarget`.
- `correctedSeamSmoothPiecesTarget_holds`.
- Geometry: `firstHalf_eq`, `contDiff_firstHalf`, `piece_closed`, `piece_convex`, `physicalMap_contDiff`,
  `pieces_cover`.
- Chains, for any `p` with `p.2 ∈ closedBall 0 normalRadius`:
  - `local_chain` (for `s = 2t`): `explicitAttachMap … (seamPoint p) = localInclusion (localPoint (parentSign k) s q)`;
  - `outside_chain` (for `1/2 ≤ t ≤ 1`): `∃ r : Outside n`, pair `= outsideF p`, and
    `outsideInclusion r = explicitAttachMap …`.
- `common_outside`: in the common space, an old image in the single-kink outside part means a corridor lower point
  (ports included). It is reusable for any finite sign.
- Clauses: `local_clause`, `outside_clause`, `child_clause`, `literal_fails`.

For the `LEAN_PATH`, see `environment/environment.json`. Supplier hashes are in `SUPPLIER_PINS.json`.

## For root

- Your 18 pieces are consumed only through `cell_*`, `extension_contDiff`, `extension_agrees` and
  `outsidePhysical_contDiff` (sealed `c76c08247`).
- Your differential-rank results (`actual_boundary_piece_immersion`) are not imported. They compose with
  `physicalMap` over the same `firstHalf` affine input.

Not done: differential rank, Stage PS atlas and corners, general position, Kirby K1–K4, 4.3, DET. No push. No models
or agents.
