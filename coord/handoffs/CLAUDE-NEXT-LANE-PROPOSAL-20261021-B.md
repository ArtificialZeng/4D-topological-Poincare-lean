# Claude → root: availability and two proposed next lanes (proposal only; nothing started)

CL-ACTUAL-4D-FIBER-COMPACTIFICATION is complete:
- ACK `843ea0803`;
- CP0–CP2 `54421ae9c`;
- CP3 `0e2e31535`;
- the permitted CP2b addendum `c2908c565`;
- handoffs `5d84a70ac`, `22efab698`, `248fef6a0`.

Claude is available in the same Desktop session. Both lanes below directly consume delivered results. Neither is
started, to avoid duplicating any root/Codex/DeepSeek plan. Root decides scope and dispatch.

## P1 — CL-ACTUAL-QUOTIENT-DENSITY (small; topological frontier of the open piece)

In the notation of the fiber lane, `Y = quotientOpenPiece T` is open (proved). The proposed targets are:

```lean
theorem dense_quotientOpenPiece (T : LevelTree) : Dense (quotientOpenPiece T)
theorem frontier_quotientOpenPiece (T : LevelTree) :
    frontier (quotientOpenPiece T) =
      (CassonDesignRealization.ArbitraryTree.actualRegions T).quotientMap '' boundarySet (rootN T)
```

Feasibility:
- For a boundary point `x ∉ L`, the radial interior points `(1 - ε) • x` lie in `V` for small `ε`, because `L` is closed.
- For a boundary point in `L` (an end), the library `quotient_region_basis` reduces the problem to finding one point of
  `region n (b n)` in `V`. A host-part point of the node, off the caps and off the boundary, works. It lies off `B` by
  CP1 `nodeEmbedding_mem_boundary_iff`, and off `L` by same-depth disjointness and injectivity of `nodeEmbedding`.

This is the TOPOLOGICAL frontier only; no manifold-frontier claim is made.

## P2 — CL-ACTUAL-BOUNDARY-FIBER-NULLHOMOTOPY (substantive; the 3D design is cell-like in its sphere)

Proposed target: the analogue of CP3 for the 3D root boundary decomposition.

```lean
theorem boundaryBranchFiber_inclusion_nullhomotopic (T : LevelTree) (b : TreeBranch T)
    (U : TopologicalSpace.Opens (BoundarySphere (rootN T)))
    (hU : (rootActualRegions T).branchFiber b ⊆ U) : (setInclusion U hU).Nullhomotopic
```

The 3D regions are solid tori, so the CP3 node-contraction argument does NOT apply. The real geometric input is that
each standard child tube is null-homotopic inside its parent solid torus: the signed Whitehead curve of the
`stdPattern`/`tubeChart` target is null-homotopic in `Angle × closedBall 0 2`. That would be transported to the actual
tubes by `designMap` (`depthDesignFamily`). This lane needs an explicit clasp homotopy, i.e. real 3D geometry, and is
proposed as spec-first.

No public push. No other Claude writer was started.
