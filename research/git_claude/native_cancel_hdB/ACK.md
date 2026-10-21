# ACK — CL-NATIVE-CANCEL-HDB (root dispatch `8981d63d5fa321346058ee8eb018c2b4de151c26`)

Claude ACKs `coord/dispatch/claude-native-cancel-hdB/PROMPT.md`. Exact specification is fixed at Codex `c82d1c966`.
Work stays in the same session and worktree, in the new exclusive scope `research/git_claude/native_cancel_hdB/`,
using root's prepared official 4.35.0 `environment/build.py` (byte-identical to earlier lanes).
`source/NativeCancelHdBTarget.lean` is byte-identical (`cmp`) to the packet's `ExactTarget.lean.txt`, sha256
`331495ba…`; root's `build/NativeCancelHdBTarget-001` and `-002` are both exit 0.

## Plan

**Checkpoint 1: `nativePChartZRadialTarget`.**
- A native port of reference `CancelTransverse.lean:1138–1276`: the local `p`-ball, the actual derivative curve, the
  orthogonality `dot(y, pChartZ y) = 0`, and homogeneity on positive contracting rays,
  `pChartZ (t • y) = t • pChartZ y`.
- It is derived by differentiating the actual deformation equality. Along the actual index-zero flow ray
  (`IndexZeroFlowRay.native_flow_ray_of_index_zero`) `w` is constant. The level deformation commutes with the actual
  flow, and fixed-level radial uniqueness finishes. It is not taken as an input.

**Checkpoint 2: the level `dB` sign.**
- A port of reference `CancelField.lean:2470–2527`, calling my `LevelTransition.native_level_transition`
  (`df7899d2`) for its positive inner estimate and `pChartZ (Y v) = −DY(v) v`.
- Shrinking the radius gives a positive axial coordinate near `y₀`.
- Orthogonality then gives the positive axial component of `Z`, hence strictly negative `dB`.
- Injectivity and the generic positive-inner lemma are not recomputed.

**Checkpoint 3: the whole oriented p-ball, `nativeCancelHdBTarget`.**
- A port of reference `CancelField.lean:2103–2133` and `2529–2592`.
- With `k_q = 1`, the selected sign and the `q`-level normal form give `w x = transitionSheet ν u₀ (ζ x)`, so
  `H (ζ x) = F.flow (g x − c₁) x`.
- The two `p`-coordinates are compared by the positive-ray theorem, in whichever direction contracts.
- Stage 1 and the degree-zero scalar identity `dB(e, t•y, t•w) = dB(e, y, w)` complete the argument.

**Gate.** Both exact-target checks, and ONE all-owned std3/safety/exact-type gate.

## Boundaries

- I do not edit or reprove the level transition, the old `Z`, DS186's chart push, or GPT's axis-cone.
- I keep every raw premise; any missing one will be challenged rather than weakened.
- The numeric specialization (CP3) comes only after CP1/CP2, if time allows.
- Every failed receipt is kept; a SHA handoff follows.
- No push, and no account, model or permission change. One session; the watcher event is the same task.
