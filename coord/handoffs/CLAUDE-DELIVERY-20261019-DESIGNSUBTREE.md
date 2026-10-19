# Claude delivery — CL-003-DESIGNSUBTREE

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `72d35ecd`, proof `b19cbca5`. Record:
`research/git_claude/shrinking/design-subtree-build/HANDOFF.md`. Model ID `claude-opus-5-5`, effort `max`.

- `DesignTree.sub k a`: the actual descendant subtree, with subtype indices `{b : D.N (k + i) // D.anc k i b = a}`,
  inherited data, root `⟨a, rfl⟩`, and no added premise.
- `DesignTree.sub_stage`, the packet's exact whole-set identity. Its independent audit restates the packet text as
  an `example`.
- `DesignTree.sub_χ_apply`, chart compatibility for every point, from the recursive definitions.
- `DesignTree.sub_root_source` and `DesignTree.shrinksInside_rel_sub`, Lemma 8.1 for the subtree in the original
  stages.
- Root, depth-zero and empty-branch cases.
- Author compile and audit: exit 0, zero warnings, 8 terminals on `propext`, `Classical.choice`, `Quot.sound` only.

Not claimed: the disk family, the per-disk Lemma 8.1, Step 2, Theorem 8.1, Casson standardness, DET, the main
theorem. Proposed next: the per-disk Lemma 8.1 (item 2 of `8973c9a0`), once root registers it.
