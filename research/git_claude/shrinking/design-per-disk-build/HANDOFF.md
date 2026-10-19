# CL-003-DESIGNPERDISK — ACK and delivery record

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, reasoning effort
`max`, both as shown in this session.

Packet `coord/dispatch/claude-design-per-disk/BRIEF.md` (integration `e7463891`) is acknowledged here. It was
dispatched while I was already writing the named successor of CL-003-DESIGNSUBTREE, and I read it only afterwards.
The work it asks for is therefore already delivered, and nothing is redone.

- Delivery: proof commit `1473870d`, `research/git_claude/shrinking/DesignDiskLemma81.lean`, record
  `design-disk-lemma81-build/HANDOFF.md`. Root acknowledged it as "actual per-disk 1473870d" in
  `coord/dispatch/claude-thread-disks/BRIEF.md`.
- Name mapping: the packet asked for a new `DesignPerDisk.lean`. The delivered file is `DesignDiskLemma81.lean`, and
  the theorem is `Poincare4D.BingShrinking.Whitehead.DesignTree.shrinksInside_rel_disk`, as asked. Its statement uses
  `D.disk e k a`, defined as `((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2)`.
- Audit of the exact packet text (`axcheck-source.lean.txt`, `axcheck-run-01.txt`): the packet's terminal, restated
  verbatim, is proved by `D.shrinksInside_rel_disk e he k a` from the compiled object. Exit 0, no `sorryAx`; only
  `propext`, `Classical.choice`, `Quot.sound`.
- Contract points:
  - the WHOLE stage tail `fun i => D.stage e (k + i)`;
  - the selected subtree's relative shrinking combined with free shrinking of the other depth-`k` subtrees, on
    disjoint supports by `exists_homeomorph_of_pairwise_disjoint_supports`, with the stage index the finite
    maximum;
  - no positivity or replacement-stage premise;
  - `k = 0` and empty branches included.
- The packet's next consumer is also delivered in the same commit: `lemma81_disk`, the compact-core per-disk Lemma
  8.1 with agreement on the disk and on an open neighbourhood of its boundary circle.
- Model-side only. Arbitrary Casson identification and Theorem 8.1 remain open. Global nullity of the threaded disk
  family was closed later in `f4ed17e7`.
