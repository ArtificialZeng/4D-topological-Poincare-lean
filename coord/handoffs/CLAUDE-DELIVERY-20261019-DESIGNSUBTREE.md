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

## Addendum — named successor written: per-disk Lemma 8.1 (`1473870d`)

Record: `research/git_claude/shrinking/design-disk-lemma81-build/HANDOFF.md`.

- `shrinksInside_rel_disk`: the stages from depth `k` on shrink by homeomorphisms fixing the plane disk of any torus
  `a : D.N k`. The subtree shrinkings are glued on the disjoint depth-`k` tori.
- `lemma81_disk`: Lemma 8.1 form on the compact core, with agreement on the disk and on an open neighbourhood of its
  boundary circle.
- `exists_ambient_homeomorph_disk`: ambient form, fixing the disk and equal to the map off the core.
- Exit 0, zero warnings, 5 terminals on the standard three axioms.

Written in a new file only, since the subtree packet names it as the successor. Root may register or adapt its
specification. Remaining Step 2 inputs: the disjoint disk family (items 4 and 5) and flatness of the images (item 6).
