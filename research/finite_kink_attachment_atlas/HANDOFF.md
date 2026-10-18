# Work in progress: actual finite-child attachment atlas

Paused for the Claude handoff on 2026-10-16. This directory is **not** part of the verified canonical 290 plus six-source delivery cutoff. No complete atlas, compatible boundary atlas, or manifold theorem for the variable-child-count attachment is claimed here.

## Per-file status

| File | Actual status at pause |
| --- | --- |
| `FiniteChildOuterModel.lean` | Entire source accepted by official Lean 4.35.0, exit 0, empty `FiniteChildOuterModel-check.log`; local `.olean` produced. No all-public axiom audit or independent review of this batch yet. |
| `ParentTubeRescaling.lean` | Entire source accepted by official Lean 4.35.0, exit 0, empty `ParentTubeRescaling-check.log`; local `.olean` produced. No all-public axiom audit or independent review of this batch yet. |
| `FiniteParentCommon.lean` | **Draft: entire-source check failed.** See `FiniteParentCommon-check.log`. Do not import it as a verified dependency or count its declarations as established. |
| `check.py` | Development source-check helper. It writes local objects and logs; it is not an independent verification gate. |

The two accepted sources have not undergone the final source-freeze/public-declaration/axiom/closure-hash author gate. Their presence and local objects do not establish the unfinished third source or final target. `HANDOFF_SOURCE_HASHES.json` records the source bytes at pause, not an audit certificate.

## Mathematical target and useful completed geometry

Target: construct actual H4 charts for `FiniteKinkActualChildren.Next parentSign count childSign`, followed by normal-coordinate compatibility with the literal kept boundary. The child counts vary with the parent kink index; zero counts must work. No atlas, manifold, framing, or standardness assumptions are intended.

All three files use namespace `Poincare4D.FiniteKinkAttachmentAtlas` and canonical dependencies, not a mixture of the old research and canonical copies.

`FiniteChildOuterModel` supplies actual common outer-band coordinates for each finite child and the old single-kink child. `oldTorus n` scales the outer base circle from radius `FiniteKinkPorts.outerRadius n` to 3 while keeping the entire normal disk unchanged. `childOldMap` and `childNewMap` are actual open embeddings; their full marking equations, marking-range membership, marking-preimage tests, and `child_boundary_iff` concern the entire source. These statements include n = 0.

`ParentTubeRescaling` addresses a necessary geometric issue: a new finite generator tube has smaller transverse radius than the old protected tube. Scaling the child's physical normal disk would send its edge into the old disk interior and would not give a boundary-preserving open comparison. Instead, this file rescales the **parent's ambient open transverse coordinates inside its genuine inward collar**. The two parent maps are actual 4D open embeddings. `rescalingMark` includes the whole closed marking, including its edge; `parentOldMap_mark`, `parentRescaledMap_mark`, and `rescaling_boundary_iff` give full-source equations. Positivity and the upper bound on the radius are explicit generic arithmetic inputs; the draft finite consumer instantiates them using the already proved finite tube radius inequalities.

## Immediate remaining compiler repairs (not performed)

The errors below are recorded in the failed check log. Repair the draft and rerun its whole source before using any of its results.

1. `isOpen_parentCommonSet`: `continuous_sigmaMk` infers a Bool-indexed family from `sign k`; explicitly specify the intended `Fin n` index and family `fun j => GlobalSelfPlumbing.Space (sign j)`.
2. `parentOldSigma`/`parentScaledSigma` embedding proofs call nonexistent `Topology.IsOpenEmbedding.sigmaMap`. Mathlib's real API is `Topology.isOpenEmbedding_sigmaMap`, an iff for `Sigma.map` with an injective index function; instantiate the index map with `id`.
3. `parentCoordinates_mark`: dependent rewriting retains `(parentCommonMark sign count a).fst` in radius and proof arguments. State/change to the explicit formula at `a.fst` before applying `rescaled_attach_eq_oldTube`, rather than rewriting through dependent Sigma proof arguments.
4. `parent_boundary_iff`: unfold `Function.comp_apply` or change the goal to `actualMap sign (parentCoordinates sign p)` before applying `actualMap_mem_boundary_iff`.

The draft already contains the actual full-parameter `rescaled_attach_eq_oldTube` calculation. Its presence does not make the whole draft accepted.

## Subsequent geometric work (not written)

After the draft compiles, build the common adjunction with child source `Sigma k, FiniteKinkAtlas.OuterWindow (count k)` and the common parent source of `FiniteParentCommon`. Prove all full-trace equations and actual open embedding comparisons into both the old Sigma of one-step attachments and the new finite-child attachment. Use `SigmaAdjunction.homeomorph` and `AdjunctionReindex.homeomorph` to access the old actual one-step charts, then cover all remaining child/parent off-trace points using `AdjunctionOffTrace`.

For the boundary, define actual kept child and parent sets by removing the strict-normal interiors of all attached markings. Establish their full-source comparisons and exact trace compatibility using `MarkedAdjunctionBoundary`; original block boundary equality alone is insufficient. Only after the complete actual cover and normal-zero equivalences are proved should an H4 atlas, literal boundary identification, or closedness theorem be claimed.

## Dependencies and replay of the existing local checks

Canonical dependencies include `Poincare4D.FiniteKinkChildrenAttachment`, `Poincare4D.FiniteKinkBoundaryAtlas`, `Poincare4D.CollarBoundaryCoordinates`, actual generator common open coordinates, the single-step attachment charts, and the actual inward collar. The main canonical sources were not edited by this branch.

The development helper uses the official toolchain at `toolchains/lean-4.35.0-darwin_aarch64`, runs from `stable435/formal`, obtains the canonical dependency path with `lake env printenv LEAN_PATH`, and prepends this study directory. From the repository root, `python3 research/finite_kink_attachment_atlas/check.py FiniteChildOuterModel ParentTubeRescaling` repeats the two accepted checks and overwrites their local logs/objects. Running it with `FiniteParentCommon` currently fails as documented. This handoff pause does not request additional runs.

All proof sources and logs in this directory are now left unchanged for packaging. No submission or completion of the original benchmark is represented by this work-in-progress directory.
