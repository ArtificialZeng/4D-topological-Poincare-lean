# Receipt MC3 — CL-ACTUAL-MULTICHILD-FRAMED: the comparison at every node of an arbitrary signed level tree

- Root dispatch `7ae03052c`. This is the exact consumer extension of CP2 (`f74f3193d`) to the actual tree caps. It does
  NOT address depth coherence.
- Read-only library consumers:
  - `ArbitraryTree.cap`, `capCoordinates`, `nodeEmbedding` (`ActualFiniteCaps`, `ActualTreeRegions`);
  - `CassonMarkedFamily.Arbitrary.baseRescale`;
  - `LevelTree`, `childCount` (`BranchingData`).
- Source: `research/git_claude/multichild_framed/ActualMultiChildTreeNodes.lean`, 141 lines, sha256
  `12fb815cbf837c0db157e5aebe05de48b0f9dcb6e8cad6ed03b2226f06a0a459`.
- **Runtime note.** Lean resolves every `Mathlib.*` module to the first `LEAN_PATH` entry that has a `Mathlib/`
  directory. In the shared runtime that entry is a peer-review symlink bank
  (`parallel_codex/proper_morse_handle_charts_peer_review/evidence/objects`). That bank lacks
  `Mathlib/Data/Setoid/Basic`, which the library `ActualTreeRegions` needs.
  - `make-mathlib-overlay.sh` builds `mathlib-objects/` in this scope. It is gitignored, symlinks only, and its sources
    are read-only. It contains the union of that bank and the official Mathlib build. All 3983 shared oleans are
    byte-identical (checked by full content comparison), so the earlier modules are unchanged.
  - `compile-mc.sh` now puts the overlay after this scope's objects.
  - CP0, CP1 and CP2 were recompiled with the new runtime. Each run exits 0 with an empty log
    (`build/recompile-MC3runtime-*.txt`).
- Official Lean 4.35.0 via `compile-mc.sh`: exit 0, empty log (`build/compile-MC3-TreeNodes.txt`).
- Owned audit (`build/AuditMC3.lean.txt`): `AUDIT-MC3 owned declarations=15 nonstandard=0` (`build/audit-MC3.txt`).
  Terminal `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `baseRescale_cofaceParam`,
  `cap_cofaceParam`, `multiChildFramed_counts`, `nodeEmbedding_child_coface`, `node_multiChildFramed` and
  `tree_multiChildFramed`.
- Controls (`build/ControlMC3.lean.txt`, `build/control-MC3.txt`; exit 1). All three fail semantically:
  1. The every-node comparison is claimed without the window product.
  2. The base-radius change is claimed unnecessary, i.e. the 1-kink and 0-kink coattaching faces are claimed to have
     equal base norm. This leaves `|outerRadius 1| = |outerRadius 0| ∨ a.2 = 0`, which is false: 8 ≠ 4.
  3. The coface of the child at kink `k` is claimed to be the source of another kink `k'`.

## Proved

- `baseRescale_cofaceParam`: `baseRescale q (cofaceParam q a) = cofaceParam 0 a`. `baseRescale` is the only place
  where a child's own kink count enters `cap`.
- **`cap_cofaceParam`**: `cap sign k q (cofaceParam q a) = multiCoface sign k a` for EVERY child kink count `q`.
- `multiChildFramed_counts`: the same glued `H` of CP2 handles children with arbitrary kink counts `count k`.
- `treeCoface T d v k a` is the actual tree cap of the child at kink `k` of `v`, with the child's own count
  `childCount T d ⟨v, k⟩`. `treeCoface_eq` identifies it with the CP0 source.
- **`nodeEmbedding_child_coface`**: in the root handle, `nodeEmbedding T (d+1) w (cofaceParam _ a)` equals
  `nodeEmbedding T d v (treeCoface T d v k a)`, for the actual child `w = (T.children d).symm ⟨v, k⟩`.
- **`node_multiChildFramed`** and `tree_multiChildFramed`: at every vertex `v` of every depth `d` of an arbitrary
  signed finitely branching `LevelTree`, ONE homeomorphism of `BoundarySphere (T.kinkCount d v)` does the following:
  - it fixes the whole attaching torus of `v` pointwise;
  - it sends the actual cofaces of ALL actual children of `v` simultaneously to
    `multiTarget (T.sign d v) (fun _ => true) (T.sign d v) k a`.

  Both are conditional on `FullProductExists` at the signs of `v`.

## Not claimed

None of the following is claimed:
- compatible choices of the per-node maps through depth;
- the τ-labelled six-stage control, radial coherence, or Thm 5.1 control;
- `FullProductExists`, Casson standardness, DET or Poincaré.
