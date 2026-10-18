# Independent semantic audit: GlobalPlumbingInwardHeight

Result: **pass, no correction requested**. The frozen author source was read and independently elaborated without edits.

Frozen source: `formal435/Poincare4D/GlobalPlumbingInwardHeight.lean`, SHA-256 `054c7b88dcd102cced86340f86fe7f3a0b2dc72dc6ae85b43104253f2283188f`.

The height is an actual coordinate formula: the minimum of the two physical local coordinate norms divided by `r`, and the outside normal norm divided by `r`. The actual two signed ports make these formulas agree. Continuity descends through the real adjunction quotient. It is not inferred from a postulated collar or supplied as a constructor field.

The bounds `0 ≤ height ≤ 1` use the actual closed-cross and outside-disk bounds. Zero height is proved equivalent to membership in the actual global singular disk image, using the independently constructed core range as the union of outside zero section and local axes. This does not replace the singular core by an assumed embedded disk.

Retained outer-collar membership is separately and exactly recognized: no local point lies in it, while an outside point belongs precisely when its outside base norm is at least 2. The reverse direction uses explicit normalization to radius 3 and time `3−norm(base)`, and includes the radius-2 face. This is the whole original compact collar, not merely a neighborhood of its initial marking.

`sideBoundary` means the actual boundary with that compact retained collar removed. Its height is 1: locally the boundary inequalities force the smaller norm to be `r`; outside, exclusion of the retained collar forces base norm below 2, so failure of the actual interior condition forces normal norm `r`. The theorem's stated direction is side-boundary-to-unit-height. The source does not falsely identify the entire boundary with the unit level; the retained outer part can have lower height.

The exact scaling identity concerns the **original** actual descended homotopy. On the local physical cross its smaller coordinate contracts by `1−t`; the other coordinate may have a different radial factor. Outside, the base stays fixed and the normal contracts by `1−t`. This yields `height(H_t p)=(1−t)height(p)`. Independently, retained-collar membership is preserved in both directions because the outside base is fixed and local homotopy points remain local. Consequently off-core-and-collar preservation correctly requires `t<1`. The numeric formula `inverseTime(H_t p)=t` for initial side-boundary points allows `t=1`, but makes no claim of an inverse or injectivity at that collapse time.

This module alone establishes no global boundary-to-complement homeomorphism or manifold theorem. Its `inverseTime=1−height` is the time coordinate; recovery of the initial boundary point is left to separate actual constructions.

Independent checks: direct full-source Lean `4.35.0-rc3` elaboration exited 0 with no diagnostics. Eight selected public axiom queries exited 0 with only `propext`, `Classical.choice`, and `Quot.sound`. Source plus five relevant dependencies retained all six hashes. Exact queries, logs, and `verification.json` are in `research/global_plumbing_inward_height_semantic/`.
