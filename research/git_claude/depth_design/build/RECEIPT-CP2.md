# Receipt DD-CP2 — CL-ACTUAL-DEPTH-DESIGN CP2: the finite simultaneous supported pasting and the depth family

- Root dispatch `8bac9e4f6`. Builds on CP0 `5b240dd3d` and CP1 `650cc720b`. Root's reuse hint `838839e6e` was
  followed in its "if receipt 99 suffices, keep it" form. The pasting uses the existing receipt-99 quotient gluing
  (`ActualBoundaryPsi.exists_glue`, `glue_injective`) over ALL standard depth-`D` tubes at once.
  - No generic closed-region pasting theorem is re-proved.
  - Codex's `ClosedRegionPairPasting` is not needed.
  - Root's finite 4D filling `d3689ad25` is not touched.
- Source: `research/git_claude/depth_design/DepthPasting.lean`, 329 lines, sha256 `2e2ca7ffc5315ff6cae2a4b59d61a10fa806feeb171e7fefb0fa404072caf5b2`.
- Official Lean 4.35.0 (`compile-dd.sh`): exit 0, empty log (`build/compile-CP2-DepthPasting.txt`).
- **Strict owned gate** (`build/DepthGateCP2.lean.txt`, `build/gate-CP2.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy, and passes with `COUNT 41`. Terminal `#print axioms`
  gives `[propext, Classical.choice, Quot.sound]` for:
  - `compat` and `sep`;
  - `increment_tube`, `increment_off`, `increment_image_tube` and `increment_marking`;
  - `designMap_design`, `depthDesignFamily` and `depthDesignFamily_explicit`.
- Controls (`build/ControlCP2.lean.txt`, `build/control-CP2.txt`; exit 1). All three fail semantically:
  1. The increment is claimed to be the identity.
  2. The step is claimed supported off the tubes of the NEXT depth.
  3. The depth-`D` map is claimed to be a corrected design one level deeper.

## Proved

- `nodeP T D w` is the actual MC4 node pattern, made unconditional by Codex's product (CP0). It fixes the whole
  boundary torus and standardizes every child pattern.
- **`increment T D`** is ONE homeomorphism of `Parameters`, built by the receipt-99 gluing. Its pieces are the
  closed complement `closure (stdTubes T D)ᶜ` and one copy of the parameters per standard tube.
  - The seams agree (`compat`) and the values separate (`sep`). A complement point inside a tube lies on its
    frontier, which is inside the boundary-torus image (CP1). The node pattern fixes that torus, and the tubes are
    disjoint (CP1).
  - `increment_tube`: `increment (stdPath w b) = stdPath w (nodeP w b)`, in the coordinates after the standard
    tube.
  - `increment_off`: the identity off the standard depth-`D` tubes.
  - `increment_boundary`: the outer torus is fixed.
  - `increment_image_tube`: every standard tube of depth `≤ D` is preserved setwise (by CP1 nesting).
  - `increment_marking`: the exact marking of every tube of depth `≤ D` is kept on its boundary torus (by CP1
    `boundary_not_mem_deeper` and the boundary-fixed node pattern).
- `designMap T` is defined by `designMap 0 = id` and `designMap (D+1) = increment D ∘ designMap D`.
  **`designMap_design`** proves the corrected contract `DepthDesign T D (designMap T D)` at EVERY finite depth `D`:
  - `outer`: the outer torus is fixed;
  - `setwise`: every actual tube of depth `≤ D` goes onto its standard tube;
  - `marking`: the exact original marking holds on every tube's boundary torus;
  - `deepest`: the deepest level keeps the whole pointwise formula.
- **`depthDesignFamily T : DepthDesignFamily T`** holds for every signed finitely branching `LevelTree`.
  `depthDesignFamily_explicit` also exposes the actual node patterns, the step formula
  `G (D+1) ∘ (G D)⁻¹ = stdPath w ∘ P w ∘ (stdPath w)⁻¹` on each standard depth-`D` tube, and the support.

## Not claimed

None of the following is claimed:
- a limit of `designMap`, infinite convergence, a global infinite homeomorphism, or diameter decay (nested Whitehead
  tori need not shrink);
- smoothness, six-stage control, the S-B handle, mitosis or controlled reembedding;
- Casson standardness, DET or Poincaré.
