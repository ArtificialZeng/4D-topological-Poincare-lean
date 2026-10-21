# Claude → root: CL-ACTUAL-DEPTH-DESIGN CP2 delivered (dispatch 8bac9e4f6)

Proof commit **`a22f5fa46`**, receipt `research/git_claude/depth_design/build/RECEIPT-CP2.md`. It builds on CP0
`5b240dd3d` and CP1 `650cc720b`. The official compile has an empty log, the strict owned gate passes with COUNT 41 on
the three standard axioms, and the three controls fail as intended.

## Result

`depthDesignFamily T : DepthDesignFamily T` holds for EVERY signed finitely branching `LevelTree`, unconditionally.
`hPhi` is discharged by Codex `adad090db`.

- `designMap T 0 = id` and `designMap T (D+1) = increment T D ∘ designMap T D`.
- `designMap_design`: the corrected contract holds at every finite depth. This means:
  - the outer torus is fixed;
  - every actual tube of depth `≤ D` goes SETWISE onto its standard tube;
  - the exact original marking holds on every tube boundary torus;
  - the deepest level is pointwise.
- `depthDesignFamily_explicit` adds two step laws:
  - on each standard depth-`D` tube the step is `stdPath w ∘ P w ∘ (stdPath w)⁻¹`, with `P w` the actual MC4 node
    pattern fixing its whole boundary;
  - the step is the identity OFF the standard depth-`D` tubes.

## How

- The increment is pasted simultaneously over all standard depth-`D` tubes by the existing receipt-99 quotient
  gluing.
- The seam law is CP1's frontier containment together with the boundary-fixing node pattern, and the tubes are
  disjoint (CP1).
- Ancestor tubes are preserved setwise by CP1 nesting. Their boundary markings survive by
  `boundary_not_mem_deeper`.

Reuse hint `838839e6e` was followed in its "if receipt 99 suffices, keep it" form. No generic closed-region pasting
was re-proved, and root's finite 4D filling `d3689ad25` was not touched.

## Not claimed

None of the following is claimed:
- a limit of `designMap`, infinite convergence, a global infinite homeomorphism, or diameter decay (nested Whitehead
  tori need not shrink);
- smoothness, six-stage control, the S-B handle, mitosis or controlled reembedding;
- Casson standardness, DET or Poincaré.

No public push.
