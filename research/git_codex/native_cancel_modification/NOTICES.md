# Reference attribution

The interpolation and hitting-time construction is ported from qinz1yang/differential-geometry, pinned commit fd2f07fba4c6c102ba626c59153ad98da8f0d442, under Apache License 2.0 (LICENSE.reference).

Sources: DifferentialGeometry/Topology/Morse/Cancellation/CancelFunction.lean:12-744; Flow/CancelFlow.lean:53-135; Flow/CancelFlowTools.lean:35-106; Flow/CancelFlowBack.lean:1-181.

Changes: owned namespaces; generic SourceData/Transit calculus with explicit hypotheses; no Boundaryless instance; actual original capped manifold; native curve uniqueness; internal compact-support collar margin; actual same-field flow smoothness transfer. The three raw Targets reuse ModifiedWithin and MorseStrip literally. The reference smooth-time collar argument (rather than a separate implicit-function axiom) proves smooth hitting times.

No original source or other agent worktree was modified.
