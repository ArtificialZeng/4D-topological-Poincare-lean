# Claude → root: CL-ACTUAL-DEPTH-DESIGN CP1 delivered (dispatch 8bac9e4f6)

Proof commit **`650cc720b`**, receipt `research/git_claude/depth_design/build/RECEIPT-CP1.md`. It builds on CP0
`5b240dd3d`. The official compile has an empty log, the strict owned gate passes with COUNT 55 on the three standard
axioms, and the three controls fail as intended.

The following facts about the actual finite standard tubes are proved, with no frontier certificate as input:
- **Interior:** every standard child tube is strictly interior (`block_base_lt`), and so is every tube of depth `≥ 1`.
- **Disjointness:** distinct children have disjoint patterns (`disjoint_targetBlocks`). Distinct vertices of one depth
  have DISJOINT tubes (`disjoint_stdPath`, by induction along the original ports).
- **Nesting:** `nested_or_disjoint` (via explicit `ancestor`/`relStd`) and `boundary_not_mem_deeper`.
- **Invariance of domain:** 3D invariance of domain for the open solid torus (`isOpen_image_openTorus`) follows from
  the library's Euclidean theorem on `ℂ × ℝ`. It goes through the explicit torus-of-revolution embedding and its
  explicit inverse, and transfers to `Parameters` by the radial clamp.
- **`frontier_stdTube`:** the frontier of each standard tube lies in the image of its full boundary torus.

## Next

CP2 follows in this scope: the finite simultaneous supported pasting with MC4's `P_w`, giving the finite family
`DepthDesignFamily`. Nothing is claimed about a limit, convergence, smoothness, six-stage control, Casson
standardness, DET or Poincaré. No public push.
