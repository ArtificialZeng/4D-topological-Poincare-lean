# Compile and axiom receipt 44 — ActualFilledCutBallBoundary.lean, checkpoint 1 (CP3 bridge, invariance, CP1)

- Dispatch `0ac2fa616` (CL-ACTUAL-FILLED-CUT-BALL-BOUNDARY); ACK `b25633823`. The user asked for the CP3 bridge
  first; CP2 follows in the same file.
- Source: `research/git_claude/shrinking/ActualFilledCutBallBoundary.lean`, 370 lines, sha256 `650895779643076617fd99770518d8ec545d4cc1dc38cc69a233c66594c6aefe`.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, with no errors and no
  warnings (`compile-filledboundary-cp1.txt`).
- Full owned audit (`AuditFilledBoundary.lean.txt`, `Lean.collectAxioms` over every namespace constant):
  `AUDIT declarations=37 nonstandard=0` (`audit-filledboundary-cp1.txt`). No sorry, admit, axiom or new `choose`.
- Control: `ControlFilledBoundary-cp1.lean.txt` claims the child boundary is the base circle `‖z‖ = 1` rather than
  the normal sphere. The compiler gives exit 1 with type mismatches, and `sorryAx` appears in dependents
  (`control-filledboundary-cp1.txt`).

## Proved

- **The fixed boundary.** `filledBoundary negative hr hle := cancellation⁻¹' {‖u‖ = 2 ∨ ‖v‖ = r}`, using the
  existing `SingleKinkCancellation.cancellation`. `actualBoundary s` is the original radius `tubeRadius`.
- **Invariance.** `homeomorph_mem_bidiskBoundary_iff`: every homeomorphism between closed bidisks of any radii
  preserves their literal boundaries. It is proved by the existing `mem_interior_range_transfer`; no IOD assertion
  is assumed.
- **Link.** `finitePair_mem_boundary_iff`: `finitePair x ∈ boundarySet 1 ↔ filledToSingle x ∈ actualBoundary s`.
  This is a proved equality of the two fixed boundaries, not an assumption that their restrictions agree.
- **CP3 bridge.** `framedFaceStatement_of_filledBoundary` and its converse
  `exists_filledBoundary_of_framedFaceStatement`: `FramedFaceStatement (actualCoface s) T` is EQUIVALENT to a
  homeomorphism `ψ : actualBoundary s ≃ₜ BoundarySphere 1` that fixes every parent outer-torus point
  (`filledToSingle (outerIn a) ↦ parentOuter a`) and sends the whole child coface to `T`. `ψ` is not constructed.
- **CP1, fixed cancellation.** `cell_mem_filledBoundary_iff`: EVERY closed child point `(z, w)`, seam and corner
  included, is on the boundary iff `‖w‖ = r`. This comes from the existing `rfl` cell formulas
  (`‖diskShift z‖ ≤ 1 < 2`); no IOD is needed here.
- **CP1, marked pair.** `childPoint_mem_boundary_iff`: `finitePair (childPoint 0 x) ∈ boundarySet 1 ↔
  ‖x.2‖ = normalRadius` for EVERY `x : CompactHandle 0`. This extends the old unglued-only
  `finitePair_childPoint_mem_boundary_iff` to the whole handle, through the explicit `diskScale` child
  coordinates.

## Not claimed

CP2 (the parent classification, next), the S³ identification `ψ`, framed CP2, cancellation standardness, DET.
