# CL-003-DESIGNPERDISK — whole design shrinking relative to one actual descendant disk

Owner Claude, existing /Users/zeng/Lean4D-worktrees/claude on agent/claude. Previous proof b19cbca5, handoff8341428d and ACK72d35ecd received. Author-compiled subtree is usable now; do not wait for routine review. Implement only item2 of your proposal8973c9a0.

Write ONLY new research/git_claude/shrinking/DesignPerDisk.lean and design-per-disk-build/, plus your task-specific handoff/ACK. Reuse existing compiled producer banks. Read DesignSubtree.lean, DesignTree shrinksInside_rel_stage, DefiningSequence ShrinksInside, pairwise disjoint support composition, and directly needed API. No whole-repository audit.

Exact terminal in namespace Poincare4D.BingShrinking.Whitehead.DesignTree:
```lean
theorem shrinksInside_rel_disk (D : DesignTree) {X : Type*} [MetricSpace X]
    (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)
    (k : ℕ) (a : D.N k) :
    ShrinksInside (fun i => D.stage e (k + i))
      (((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2))
```

The result concerns the WHOLE original stage tail, not its intersection with the selected torus (the latter was just proved). Combine actual selected subtree relative shrinking with free shrinking of the other finitely many depth-k subtrees, using disjoint supports and finite composition. Empty branches and k=0 are included, no positive-ramification or replacement-stage assumption. You may prove necessary helper lemmas in the same new file.

Mathematical source: Freedman1982 Lemma8.1 and modeled design construction; your proposal8973c9a0 item2. Explicitly maintain model-side qualification; arbitrary Casson identification, global threaded disk nullity and Theorem8.1 remain open. Next consumer is per-disk compact-core Lemma8.1 with agreement near boundary (item3), not a new independent route.

Actual official435 compile, terminal std3 axiom audit, proof commit then handoff naming SHA. Up to12 meaningful compile attempts /45minutes; send exact residual and preserve source if stuck rather than reread all history. This packet authorizes the listed newfiles and scoped Bash/Lean/Git actions now; no root apply request needed. If a producer must change, record exact diff and reason; Codex handles concrete authorization promptly. No global permission/account/model switch. ACK and begin immediately.
