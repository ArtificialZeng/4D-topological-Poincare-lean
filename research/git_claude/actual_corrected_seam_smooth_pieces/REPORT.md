# REPORT — CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES

Contract: integration `c924b14bd`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_corrected_seam_smooth_pieces/`.
Commits: ACK `fef929640`, freeze `a783cd097`, proof `ad9765a2d`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.correctedSeamSmoothPiecesTarget` (sha `f69e468e`) is
PROVED: `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `47aea0ef`).

The statement is for EVERY `n`, `parentSign`, `count`, `childSign` and `k`, on the WHOLE seam domain
`D = Icc 0 1 ×ˢ closedBall (0:ℂ) normalRadius`. That includes the phases 0, 1/2 and 1 and the full closed normal disk.
The parameter is the original `a(t,w) = ((circleCoordinate (count k)).symm t, w)`, and the parent normal is scaled by
the SAME `diskScale`, `radius parentSign k / normalRadius`.

1. **19 closed convex pieces.** The index is `Piece ⊕ Unit` (root's 18 + 1).
   - Local: `S_j = D ∩ {t ≤ 1/2} ∩ A⁻¹(cell (parentSign k) j)`, with the contract's affine
     `A(t,w) = (lineMap leftParameter rightParameter (2t), Re(scaled w), Im(scaled w))`.
   - Outside: `S_out = D ∩ {1/2 ≤ t}`.
   - Every piece is closed and convex, and their union is exactly `D`.
2. **Globally smooth physical maps.** `F_j = extension (parentSign k) j ∘ A` and `F_out = outsideF` are `ContDiff ℝ ∞`
   on all of `ℝ × ℂ`. Here `outsideF` is `translation k` applied to root's `outsidePhysical`. The pieces overlap at
   `t = 1/2` and along cell faces, and each description is kept separately. No global smoothness of the piecewise map
   is claimed.
3. **Actual local representative on each of the 18 pieces.** It is
   `r = ActualSeamCornerLocusProof.localPoint (parentSign k) ⟨2t,_⟩ (transverseCoordinates …)`, with:
   - `closedRealization (parentSign k) r = F_j p`;
   - `FiniteKinkPlumbing.localInclusion parentSign k r = explicitAttachMap parentSign count k (a p)`;
   - `childrenInclusion ⟨k, correctedMark (childSign k) (a p)⟩ = parentInclusion (localInclusion parentSign k r)`.
4. **Actual outside representative on the 19th piece.** It is `r_out = translatedOutside k c : FiniteKinkPorts.Outside n`,
   with:
   - the literal pair `((r_out.1 : ℂ), (r_out.2 : ℂ)) = F_out p`;
   - `outsideInclusion parentSign r_out = explicitAttachMap parentSign count k (a p)`;
   - the same `childrenInclusion = parentInclusion (outsideInclusion parentSign r_out)` equation.
5. **Child.** `correctedMark (childSign k) (a p) = outsideInclusion (childSign k) (outerMark (markingTwist …))`, by `rfl`.
   Its physical pair equals the existing `ActualCorrectedMarkSmoothLiftNext.physical (childSign k) p`.
6. **Spec correction (proved).** The contract's literal outside time `2t − 1` is FALSE. The `¬` clause is part of the
   frozen target.

## Spec defect and correction

The defect was reported in ACK `fef929640` before freezing.

- **Correction.** By `periodicFamily_second_half`, the outside leg at `z = (1+s)/2` is
  `outsideFamily (unitInterval.symm s, q)`. So the outside time is `1 − (2t − 1) = 2 − 2t`, not `2t − 1`.
- **Counterexample** at `(t,w) = (1/2, 0)`, proved as `literal_fails`. Suppose an outside representative had pair
  `outsideF_literal` and the same `explicitAttachMap` value.
  - Injectivity of `FiniteKinkPlumbing.outsideInclusion` would make it the actual one.
  - Then injectivity of `translation k` gives `gamma 0 0 = gamma 1 0`.
  - That means `1 + portRadius·direction 0 = −1 + portRadius·direction 0`, i.e. `1 = −1`.
- Nothing else was weakened. The 19 pieces, `D`, `A`, `diskScale` and the translation are all as in the contract.

## Route

- **Local chain** (`local_chain`). `oldMap (coordinateLift x)` is computed by `coordinateLift_periodicFamily`,
  `periodicFamily_first_half` and `localPoint_formula`. This equals `oldMap_local` of the local point, so injectivity
  of `oldMap` (`isOpenEmbedding_oldMap`) identifies the common points. Then `actualMap = tube = explicitAttachMap`.
- **Local realization.** `localPoint_realization` gives `polarMap ∘ localCoordinates`, which is `localPhysical (A p)`.
  Root's `extension_agrees` on the cell then gives `F_j p`. Root's piece results are consumed, not reproved.
- **Corridor lemma** (`common_outside`). Every common point `x` with `oldMap x = ⟨j, outsideInclusion o⟩` is
  `adjunctionLower ⟨j,c⟩` with `oldOutside c = o`. The proof is by cases on `adjunction_inclusions_cover`:
  - lower: `Sigma.mk.inj` and closed-embedding injectivity;
  - cell: `adjunction_cell_eq_lower_iff` gives a port, and `adjunction_coherence` gives `adjunctionLower (commonPort …)`.

  This is the SAME chosen radius; no stronger radius assumption is used.
- **Outside chain** (`outside_chain`). `periodicFamily_second_half` and the corridor lemma give the outside point.
  Then `translatedOutside` with `actualMap_outside` (by `rfl`) terminates in the original `explicitAttachMap`.
- **Coherence.** On both sides it is the original `CoreFramedTubeBridge.corrected_coherence`, rewritten by the chain.
  The quotient construction is not reproved.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| CorrectedSeamSmoothPiecesTarget | -001 exit 0, 0 warnings | f69e468e | a3831ab6 |
| CorrectedSeamSmoothPiecesRaw | -001 exit 0, 0 warnings | 47aea0ef | 22a024ea |
| CorrectedSeamSmoothPieces | -001 exit 0, 0 warnings | ded039d6 | f2b2b899 |
| GateCorrectedSeamSmoothPieces | -001 exit 0, 0 warnings | 894e8eaa | 31a03af9 |

- Environment sha `a70342f6…`: own objects, then my sealed `actual_corrected_mark_smooth_lift` and
  `actual_seam_corner_locus`, then root's sealed `actual_periodic_boundary_smooth_pieces`, then the official435 path.
- `SUPPLIER_PINS.json` pins 16 supplier oleans, with matching receipts for the research ones.
- Root's `BoundarySmoothPieces{Main-002,Maps-004,Cells-004,Target-001}` receipt sources equal `c76c08247` byte for
  byte.

Gate results:
- **ALL40** (private 0, generated 8): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 42,466 constants. Collaring-type names: 0.
- **USES** (40 names): the frozen `piece`, `physicalMap`, `outsideF`, `outsideF_literal` and `seamPoint`; root's
  `cell_closed`, `cell_convex`, `cells_cover`, `extension_contDiff`, `extension_agrees` and `outsidePhysical_contDiff`;
  `explicitAttachMap`, `corrected_coherence`, `childrenInclusion` and `parentInclusion`;
  `coordinateLift_periodicFamily`, `isOpenEmbedding_oldMap`, `oldMap_local`/`_outside`, `actualMap`, `commonPort` and
  `translatedOutside`; `localInclusion`, `outsideInclusion` and both closed-embedding lemmas; the three adjunction
  lemmas; my `periodicFamily_first_half`/`_second_half`, `localPoint_realization`, `twist_base`/`_normal` and
  `physical`; `correctedMark`, `markingTwist`, `outerMark`, `gamma_zero` and `gamma_one`.
- **Imports.** `IMPORTED-SEALED` asserts that root's `BoundarySmoothPieces*` are imported. Root's differential-rank
  scope `actual_boundary_piece_immersion` (substring `BoundaryPiece`), `InteriorSmooth`, `PositiveStageCollar` and
  `StageBoundaryLayers` are asserted NOT imported.

Development: 8 probe runs (`PROBE_PROVENANCE.md`); failures 001 and 004 were fixed. Run 006 was a diagnostic name
lookup killed by the probe's own 240 s timer. It was rerun changed, as 007.

## Remaining (not this leaf)

- The differential rank of root's pieces (root, `actual_boundary_piece_immersion`). Not duplicated here.
- The full Stage PS atlas, corner treatment at the concave seam rims, and general position.
- Prescribed Kirby framing K1–K4. The integer `correction` twist on the child is NOT a reference zero framing.
- 4.3, Whitney/DET, Casson standardness.

The original theorem is incomplete. There is no completion percentage.
