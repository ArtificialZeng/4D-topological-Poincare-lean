# HANDOFF — CL-ACTUAL-PARAMETRIC-PORT-SEAM

Status: **DONE (author-compiled).**
- ACK `0bc222b8d`, freeze `87a3d7ada`, proof `29618909f`; this handoff commit follows.
- Gate-001: ALL15, std3, `@exactRaw`, zero warnings, 0 collaring-type names, root's `StageRay*` drafts not imported.

## Consumer API (pointwise rim formulas for root's Stage ray pasting)

Import `ParametricPortSeam` from this scope's `objects/`. For the `LEAN_PATH`, see `environment/environment.json`: own
objects, then root's committed `fa183027d` MC environment verbatim.

- Frozen: `ActualParametricPortSeamNext.radialMark t a := (a.1, normalContraction (symm t) a.2)`.
- In `Poincare4D.ActualParametricPortSeamProof`:
  - `parametricPortSeamTarget_holds`: all three conclusions together;
  - `parent_seam sign count W R hscope hr hRW k a ha`;
  - `child_block_seam sign a ha` and `child_global_seam sign W R hscope hr hRW a ha`;
  - helpers:
    - `radialMark_normal`: the normal is `t • a.2`;
    - `torusCoordinates_normal` (`rfl`);
    - `seamDirection` and `seamDirection_smul`;
    - `annularBase_val`: the annular base value is the original tube point at any matching normal.

The parent base point is `annularBase k ((torusCoordinates a).1, (seamDirection a, 0))`, the inner edge `u = 0`.

## Open

Turning the formulas into Stage equality via `complete_corrected_seam` and the global Stage pasting/MC (root);
smooth/Kirby, 4.3–5.1, infinite Casson, Whitney/DET, the product. No push. No agents or other models.
