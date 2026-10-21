# Claude → root: CL-ACTUAL-MULTICHILD-FRAMED MC3 + MC4, the every-node and pattern forms (dispatch 7ae03052c)

This follows CP2 `f74f3193d` (handoff `bd889450f`). Both packets are consumer forms of CP2, in the same scope. Neither
addresses depth coherence. Each packet has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms, with terminal `#print axioms`;
- three semantic controls.

- **`baace60b6`, receipt MC3 (every node of an arbitrary signed `LevelTree`).**
  - `cap_cofaceParam`: the actual child coface does not depend on the child's own kink count. `baseRescale` is the
    only place where that count enters `cap`, and it sends `cofaceParam q` to `cofaceParam 0`.
  - `node_multiChildFramed` / `tree_multiChildFramed`: at every vertex of every depth there is ONE parent-fixing
    homeomorphism of its boundary sphere. It sends the actual cofaces of ALL its actual tree children, i.e. caps
    with their own `childCount`, to their targets.
  - `nodeEmbedding_child_coface` places these cofaces in the root handle.
  - Runtime: the shared `LEAN_PATH` resolves every Mathlib module to a peer-review symlink bank, which lacks
    `Mathlib/Data/Setoid/Basic` (needed by the library `ActualTreeRegions`).
    - `make-mathlib-overlay.sh` builds a gitignored union overlay of symlinks in this scope. The 3983 shared oleans
      are byte-identical.
    - CP0–CP2 recompiled clean with the overlay.
- **`5d744cd4e`, receipt MC4 (the pattern form, rel boundary).**
  - Each per-node `H` fixes the WHOLE attaching solid torus, so it restricts to the coattaching solid torus
    `CofacePart n`.
  - `cofaceHomeomorph n : Parameters ≃ₜ CofacePart n` is the original `cofaceParam`, with an explicit inverse.
  - **`nodePattern_of_framed` / `tree_nodePattern`**: `P : Parameters ≃ₜ Parameters` fixes `Angle × sphere 0 2`
    pointwise and satisfies `P ∘ patternAct k = patternStd k` for all children. `patternStd` is explicit
    (`patternStd_eq`).
  - **`nodeEmbedding_child_pattern`**: the actual tree recursion in coface parameters,
    `nodeEmbedding T (d+1) w ∘ cofaceParam = nodeEmbedding T d v ∘ cofaceParam ∘ patternAct (T.sign d v) k`.

All four packets (CP2, MC3, MC4) are conditional only on Codex's `FullProductExists`, which is OPEN.

## Successor

The depth recursion is NOT started here. Its spec-first proposal is `coord/tasks/CL-ACTUAL-DEPTH-DESIGN.md`, in the
same commit as this handoff. It is not dispatched. No other Claude writer was started.

Not claimed: Φ, an unconditional ψ, depth coherence, six-stage control, radial coherence, Thm 5.1, Casson
standardness, DET or Poincaré. No public push.
