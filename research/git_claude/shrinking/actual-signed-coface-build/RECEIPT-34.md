# Compile and axiom receipt 34 — ActualSignedCoface.lean, child boundary iff and corrected-target proposal

- Source: `research/git_claude/shrinking/ActualSignedCoface.lean`, 527 lines, sha256 `6f279693063bf40ec0728ef62e89b2ddd154c5456d7230dcdd653cf517e62129`.
  This extends receipt 33 (`34c094d0`).
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0. The output
  (`compile-cp2iff.txt`) is four terminal queries, each `[propext, Classical.choice, Quot.sound]`.
  There is no `sorry`, `admit` or `axiom`.
- Control: `ControlCoface-CP2iff.lean.txt` weakens the right side to `‖w‖ ≤ normalRadius`, a false statement. The
  compiler gives exit 1, and `sorryAx` appears (`control-cp2iff.txt`).

## Proved

- `finitePair_childPoint_mem_boundary_iff`: an unglued actual child point (`‖base‖ < outerRadius 0`) maps to the
  parent product boundary **iff** it is on the child's literal normal sphere. This is the child part of the intrinsic
  boundary of the actual `Filled`, by IOD in both directions.

## Proposal only (definitions, nothing asserted)

- `signedTubeParam₀ s a`: the zero-framed tube `tubeChart (u, u.toCircle² · z)`, conjugated iff `s`.
- `CorrectedSignedFramedCheckpoint c`: the CP2 shape with `signedTubeParam₀ (xor s c)`. The derived convention is
  `c = true`. This is for root to adopt or replace; the fixed contract is unchanged.
