# ACK — CL-ACTUAL-TYPE-II-DESCENDANT-TRACE (root 28088cb39)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_descendant_trace/`.

## Authority

Codex root `integration 28088cb39` (`coord/lead/tasks/CL-ACTUAL-TYPE-II-DESCENDANT-TRACE/TASK.md`, `task.json`)
authorizes this successor for the SAME author. The current margin packet of `CL-ACTUAL-TYPE-II-FIRST-HEIGHT` was
finished and handed off first (`d064b0a52` / `d116f0059`). Root's note is author-read, and its delivery is ACKed here.
No second process is started.

## Frozen raw target

The target is `source/TypeIIDescendantTraceTarget.lean`, with official receipt `TypeIIDescendantTraceTarget-001`. It
was frozen before any proof and follows root's shape verbatim.
- `Desc T D w j = {v : Vertex T (D + 1 + (j + 1)) // ancestor T (D + 1) (j + 1) v = w}`.
- `par j` is the literal `T.children` projection, with the ancestor recursion as its proof.
- `descPiece … j (h, v) = hatch h ∩ sourceRead T D w L ⁻¹' tubeOf T (D + 1 + (j + 1)) v.val`.

For every `j`, `descendantTraceTarget` asserts:
1. compactness, and `⊆ interior (hatch h)`;
2. pairwise disjointness;
3. the exact source biconditional on `truncDisk 2`;
4. nesting `descPiece (j + 1) (h, v) ⊆ interior (descPiece j (h, par j v))`;
5. at depth 0, a canonical vertex-keeping `Desc 0 ≃ Succ` identifying the pieces with `successorPiece`.

## Planned proof

It uses originals and the proved first-height lemmas only.
1. **Strictness at every depth.** `stdPath_ancestor` and `relStd_succ_interior` give it. With
   `sourceRead_tube` / the exact `J` norm, they give the strict hatch interior. The edge is excluded as in
   `trace_iff`.
2. **Disjointness.** `disjoint_stdPath`, and the hatch disjointness.
3. **Nesting.**
   - The parent open set is `U = toPair '' (stdPath (par v) '' interiorP)`. It is open by `isOpen_image_openTorus`,
     invariance of domain in `S¹ × ℂ` from `DepthTubes`.
   - `U` lies inside the parent tube, and it contains the child's read by the strict original parameters.
   - `sourceRead` is continuous at points of the open hatch interior, from `continuousOn_sourceRead` on
     `spanDomain`. That gives an open source neighbourhood inside the parent piece.
   - Global continuity of `stagePlacement` / `sourceRead` is never assumed.

## Guard and coordination

The guard is 240 s / 8 GiB / 8M. The environment is the first-height path with this scope's own regenerated Mathlib
overlay (certificate `1a17cfdf…`). There is no overlap with Codex's Whitney-piping lane.

## Not claimed

- the all-depth height limit, and diameter decay;
- the shared-prefix coding, and the hairs;
- Lemma 8.1, and Step 3;
- Casson standardness, DET and Poincaré.

The original theorem remains INCOMPLETE.
