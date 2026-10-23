# CX-ACTUAL-KINKY-BLOCK-CORNER

The original corner identity is proved, on every actual finite signed kinky block, including zero kinks:

`closure (boundarySet sign \ range (correctedMark sign)) ∩ range (correctedMark sign) = correctedMark sign '' torusBoundary n`.

Main theorem: `Poincare4D.ActualKinkyBlockCorner.actualKinkyCornerTarget_holds`.
Literal raw theorem: `Poincare4D.ActualKinkyBlockCorner.actual_original_kinky_block_corner`.

This discharges the `corner_eq` component of the earlier source-faithful p.379 mapping-cylinder contract. It does not construct that mapping cylinder or prove 4.4/5.1. The positive boundary remains the exact closure printed on p.379; it was not redefined to force the desired answer.

## Actual proof

- The old complete corrected marking has the same image as the old raw full marking, and its parameter torus boundary has the same image. These existing identities are used only to calculate; the output restores the literal corrected marking.
- On the original outside component, membership in the negative face is equivalent to base norm equal to the original outer radius. Injectivity of the original outside inclusion proves both directions.
- Every negative-face point belongs to the existing open outer band of the **same quotient**. Pulling closure back through `FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap`, the physical-boundary formula forces normal norm equal to `normalRadius`. The normal sphere is closed, so the same equality holds in the closure. This proves the forward inclusion.
- For the reverse inclusion, keep the same normal-boundary point and move the base by
  `(1 − t / (2 * outerRadius n)) • z`, with `t : unitInterval`.
  Its base norm is `outerRadius n − t/2`, so the original outer-band lemma keeps every point in the original base, and for every `t>0` the quotient point lies in physical boundary minus the entire negative face. Continuity at `t=0` proves membership in the literal closure.

No mapping-cylinder existence, smoothness, reembedding, framing success or new geometric premise is used. No supplier is modified or recompiled.

## Exact suppliers

- Spec/consistency: `c14ad62aa00babb34f4c5b1f51c1747eb41fa157`, scope `actual_reembedding_contract`, `ReembeddingCoreTarget` and `ReembeddingCoreConsistency`.
- `FiniteKinkQuotient.lean`: `isClosedEmbedding_outsideInclusion`, `outerOpenMap`, `isOpenEmbedding_outerOpenMap`.
- `FiniteKinkBoundaryDefs.lean`: `outsideInclusion_mem_iff`, `outsideBoundary_iff`.
- `FiniteKinkPorts.lean`: `outer_band_mem_base`, `outerRadius_pos` and literal port/marking definitions.
- `FiniteCorrectedOuterMark.lean`: `range_correctedMark`, `correctedMark_boundary_image`.

## Remaining exact obligation

`ActualReembeddingContract.actualBlockMappingCylinderTarget` is still unproved. Its continuous projection, mapping-cylinder homeomorphism, pointwise core/free-end identities and relative entire negative-face image remain to construct; the independent corner equality is now available with no new assumptions. After that, multi-stage connecting cylinders, relative smooth reembedding, complement-group control and actual controlled limit remain separate work. No Casson standardness, DET or final theorem completion is claimed.

## Validation

Target frozen before the main proof. Official Lean 4.35 source-bound builds; failed first Core attempt retained. Literal raw target type is checked definitionally equal to the main/frozen target. The complete owned declaration audit checks transitive std3 axioms and safety, including generated/private declarations. See `VERIFICATION.json` and the final build receipts. This is author verification, not an independent full-chain mathematical audit.
