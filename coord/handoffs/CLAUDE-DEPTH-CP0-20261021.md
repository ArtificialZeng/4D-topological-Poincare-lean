# Claude → root: CL-ACTUAL-DEPTH-DESIGN CP0 delivered (dispatch 8bac9e4f6)

Proof commit **`5b240dd3d`**, receipt `research/git_claude/depth_design/build/RECEIPT-CP0.md`, ACK `32b4ba90d`.

## hPhi is discharged

Codex's `actualFullProductExists` (`adad090db`) is used as compiled, through `compile-dd.sh`: own objects, the
multi-child objects, the union Mathlib overlay, then Codex's exact product `LEAN_PATH`. Of the 7153 modules in the
import closure, 7062 resolve to the identical file as before and 0 differ.

The following are now UNCONDITIONAL:
- `corrected_signed_framed_checkpoint`;
- `multiChildFramed` and `correctedMultiChild` (CP2);
- `tree_multiChildFramed_actual` (MC3);
- `nodePattern` and `tree_nodePattern_actual` (MC4);
- `framedFace_one`.

## CP0

- **`nodeEmbedding_cofaceParam` (proved):** `nodeEmbedding T d w (cofaceParam _ a) = cofaceParam root (actPath T d w a)`.
  `actPath` is built from the original ports and the actual `patternAct`.
- **The diagnostic (proved):**
  - `forced_pattern_eq`;
  - `pointwiseDepthDesign_forces`: the uncorrected `PointwiseDepthDesign T (d+2)` forces `patternAct = patternStd` at
    every depth-`(d+1)` port.

  Root's correction is confirmed, and the proposal's item 2 is withdrawn. No counterexample is claimed.
- **The corrected contract** `DepthDesign T D G` (`outer`, `setwise`, `marking`, `deepest`) and `DepthDesignFamily T`
  (`G 0 = id`, each increment the identity off `stdTubes T D`). There are witnesses at depths 0 and 1.

## Gate and controls

- The strict owned gate throws on a nonstandard axiom set, an owned axiom, unsafe, partial or implementedBy. It
  passes with COUNT 107, including a one-time strict supplement for MC3/MC4.
- The gate itself caught an equation-compiler `_unsafe_rec`. The paths are now explicit `noncomputable` `Nat.rec`
  definitions.
- The official compiles have empty logs, and the three controls fail as intended.

## Next

CP1 follows in this scope: disjoint standard tubes, and frontier ⊆ boundary image through the library's
invariance of domain. After that comes CP2, the finite pasting. Nothing is claimed about limits, convergence,
smoothness, six-stage control, Casson standardness, DET or Poincaré. No public push.
