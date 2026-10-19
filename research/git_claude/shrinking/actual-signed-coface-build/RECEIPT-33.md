# Compile and axiom receipt 33 — ActualSignedCoface.lean, target-independent CP2 infrastructure

- Source: `research/git_claude/shrinking/ActualSignedCoface.lean`, 464 lines, sha256 `8e95bc674535218c58cd64f54bb6bda725a1d2d138bde10f3b36a71fdd3b2097`.
  This extends receipt 32 (`e33e1bf1`); CP0 and CP1 are unchanged.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0. The output
  (`compile-cp2infra.txt`) is exactly three terminal queries, each `[propext, Classical.choice, Quot.sound]`.
  There is no `sorry`, `admit` or `axiom`.
- Control: `ControlCoface-CP2infra.lean.txt` drops the outer-specification hypothesis `hQ`. The compiler gives exit 1,
  and `sorryAx` appears in the reduction (`control-cp2infra.txt`).

## Proved (no target asserted)

- `homeomorph_mem_boundarySet_iff`: every homeomorphism `CompactHandle q ≃ₜ CompactHandle q'` preserves the
  literal product boundary. This is invariance of domain in both directions.
- `boundaryRestrict`: its restriction `BoundarySphere q ≃ₜ BoundarySphere q'`.
- `FramedFaceStatement Φ T`: the CP2 shape for any face map and target.
  `signedFramedWhiteheadCheckpoint_iff` rewrites the contract's CP2 in this shape.
- `framedFaceStatement_comp_iff`: composing the face with a handle homeomorphism fixing the whole parent attaching
  torus does not change the statement.
- `framedFaceStatement_witness_iff`: for ANY `Q : Filled ≃ₜ CompactHandle 1` with the actual outer specification of
  `finitePair` (`finitePair_outer`), the actual coface statement is equivalent to the same statement for
  `Q ∘ childPoint ∘ cofaceParam 0`. So the opaque `Classical.choose` is irrelevant to every CP2-type target, and an
  explicit marked pair may be used.

## Status

The CP2 target as specified is false: see `CP2-FRAMING-OBSTRUCTION.md`, `6ae1904d`. This infrastructure is needed for
any corrected target.
