# Receipt DD-CP0 — CL-ACTUAL-DEPTH-DESIGN CP0: hPhi discharged, actual path identity, diagnostic, corrected contract

- Root dispatch `8bac9e4f6`, ACK `32b4ba90d`. Scope: `research/git_claude/depth_design/`.
- **Runtime** (`compile-dd.sh`). The `LEAN_PATH` is built in this order:
  1. this scope's objects;
  2. the multi-child objects;
  3. the union Mathlib overlay;
  4. the EXACT dependency `LEAN_PATH` of Codex's actual full product
     (`target_window_signed_quadrant_pasting/environment/environment.json`).

  The import closure has 7153 modules. Simulating Lean's resolution gives:
  - 7062 resolve to the SAME file as in the multi-child runtime, and 0 resolve differently;
  - the other 91 exist only in the new runtime (Codex's product chain).

  So every earlier module is loaded from the identical object.
- Sources:
  - `DepthActualInputs.lean`: 132 lines, sha256 `e27e66c79455a8c489d53c547c4b4ba67b46cbb2a504072eff61e874b9ad705e`;
  - `DepthDesignContract.lean`: 186 lines, sha256 `732b9501bb8f85538785b9e7ee7c8e52afbdabaca2f32dc9907cbd277d5a8522`.
- Official Lean 4.35.0: both exit 0 with empty logs (`build/compile-CP0-*.txt`).
- **Strict owned gate** (`build/DepthGateCP0.lean.txt`, `build/gate-CP0.txt`; exit 0).
  - It THROWS on a nonstandard axiom set, an owned axiom, or an unsafe, partial or implementedBy declaration.
  - It passes with `COUNT 107`:
    - `ActualMultiChildTreeNodes` 15 and `ActualMultiChildPattern` 35. This is the one-time strict supplement for
      MC3/MC4, which before had only count-printing audits.
    - `DepthActualInputs` 17 and `DepthDesignContract` 40.
  - All are on the standard three axioms.
  - Terminal `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
    - `fullProduct` and `corrected_signed_framed_checkpoint`;
    - `multiChildFramed`, `correctedMultiChild`, `tree_multiChildFramed_actual` and `tree_nodePattern_actual`;
    - `nodeEmbedding_cofaceParam`, `pointwiseDepthDesign_forces` and `depthDesign_one`.

    `forced_pattern_eq` uses only `[Quot.sound]`.
  - The gate first REJECTED the equation-compiled `stdPath` because of its compiler artifact `stdPath._unsafe_rec`.
    The two paths are now `noncomputable` explicit `Nat.rec` definitions, so no unsafe auxiliary declaration exists.
- Controls (`build/ControlCP0.lean.txt`, `build/control-CP0.txt`; exit 1). All three fail semantically:
  1. The uncorrected pointwise design at depth two is claimed with the identity.
  2. The original tree is claimed to place cofaces by the STANDARD path.
  3. The actual and standard depth-one paths are claimed definitionally equal.

## hPhi discharged (Codex `adad090db`, `actualFullProductExists`, used as compiled)

All of the following are now unconditional:
- `fullProduct`;
- `corrected_signed_framed_checkpoint : CorrectedSignedFramedCheckpoint true` (boundary-psi CP3);
- `multiChildFramed sign : MultiChildFramedStatement sign (fun _ => true) sign` and `correctedMultiChild` (CP2);
- `multiChildFramed_counts_actual` and `tree_multiChildFramed_actual` (MC3);
- `nodePattern` and `tree_nodePattern_actual` (MC4);
- `framedFace_one` (`n = 1`).

The file also proves that `patternAct` and `patternStd` are continuous injections, through
`patternStd = P ∘ patternAct`.

## CP0

- `actPath T d w` and `stdPath T d w` are the actual and the standard pattern paths along the ORIGINAL ports
  `T.children`. **`nodeEmbedding_cofaceParam`** (proved) states
  `nodeEmbedding T d w (cofaceParam _ a) = cofaceParam root (actPath T d w a)`.
- **The diagnostic** (proved):
  - `forced_pattern_eq`: pointwise parent and child equalities, together with an injective standard parent, force
    `pA = pS`;
  - `pointwiseDepthDesign_forces`: the uncorrected `PointwiseDepthDesign T (d+2)` forces
    `patternAct = patternStd` at every port of depth `d + 1`.

  MC4 supplies only `P ∘ patternAct = patternStd`. The proposal's item 2 is therefore withdrawn. No counterexample is
  claimed.
- **The corrected contract** `DepthDesign T D G` has four laws:
  - `outer`: `G` fixes the outer torus pointwise;
  - `setwise`: every tube of depth `d ≤ D` is matched setwise;
  - `marking`: on the parameter boundary `‖a.2‖ = 2`, the marking is exact pointwise;
  - `deepest`: the deepest level `D` is pointwise.

  `DepthDesignFamily T` asks for `G 0 = id` and designs at every depth, with each increment
  `G (D+1) ∘ (G D)⁻¹` the identity off `stdTubes T D`.
- Nonvacuity: `depthDesign_zero` (the identity) and `depthDesign_one` (the root node pattern of MC4).

## Not claimed

None of the following is claimed:
- the finite family (CP2), and the disjointness and frontier facts (CP1);
- any limit, infinite convergence, diameter decay or smoothness;
- six-stage control, Casson standardness, DET or Poincaré.
