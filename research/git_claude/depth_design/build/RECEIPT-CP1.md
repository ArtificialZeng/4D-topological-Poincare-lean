# Receipt DD-CP1 — CL-ACTUAL-DEPTH-DESIGN CP1: the actual finite standard tubes

- Root dispatch `8bac9e4f6`. Builds on CP0 `5b240dd3d`.
- Source: `research/git_claude/depth_design/DepthTubes.lean`, 367 lines, sha256 `db3e80f8116b06ca6b8a277f4494cc09ab2becdcedef5a586b4511d140bdee23`.
- Official Lean 4.35.0 (`compile-dd.sh`): exit 0, empty log (`build/compile-CP1-DepthTubes.txt`).
- **Strict owned gate** (`build/DepthGateCP1.lean.txt`, `build/gate-CP1.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy, and passes with `COUNT 55`. Terminal `#print axioms`
  gives `[propext, Classical.choice, Quot.sound]` for `stdPattern_interior`, `disjoint_stdPath`,
  `nested_or_disjoint`, `boundary_not_mem_deeper`, `isOpen_image_openTorus`, `isOpen_image_interiorP` and
  `frontier_stdTube`.
- Controls (`build/ControlCP1.lean.txt`, `build/control-CP1.txt`; exit 1). All three fail semantically:
  1. A standard child tube is claimed to reach the outer torus. This leaves `2 ≤ ‖·‖`, which does not follow.
  2. A standard child pattern is claimed disjoint from ITSELF. That needs `k ≠ k`.
  3. A tube frontier is claimed inside the image of the OPEN solid torus.

## Proved (no frontier certificate input)

- **Standard child patterns.**
  - `stdPattern_interior`: every standard child tube lies strictly inside the open solid torus. This comes from the
    explicit target bound `block_base_lt`.
  - `disjoint_stdPattern`: distinct children have disjoint standard tubes, by `disjoint_targetBlocks`.
- **Tubes of the same depth.**
  - `stdPath_succ_interior` and `stdPath_interior`: every tube of depth `≥ 1` lies in the open solid torus.
  - **`disjoint_stdPath`**: distinct vertices of the same depth have DISJOINT standard tubes. The proof is by
    induction along the original ports `T.children`.
- **Nesting.**
  - `ancestor` and `relStd` are explicit `Nat.rec` definitions, with `stdPath_ancestor` relating them.
  - **`nested_or_disjoint`**: a deeper tube lies inside its ancestor's tube and is disjoint from every other tube of
    that depth.
  - **`boundary_not_mem_deeper`**: the boundary torus of a tube meets no strictly deeper tube.
- **Three-dimensional invariance of domain.**
  - `isOpen_image_openTorus`: an injective continuous self-map of the open solid torus `Angle × ball 0 2` has open
    image. It is reduced to the library `DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq`
    on `ℂ × ℝ`. The reduction goes through the explicit torus-of-revolution embedding `torusRev`, with its explicit
    inverse `torusInv` on `revSet` and the continuity of `arg` away from `0`.
  - `isOpen_image_interiorP` transfers this to `Parameters`, via the radial clamp `fromAC`.
- **`frontier_stdTube`**: for every vertex `w` of every depth,
  `frontier (range (stdPath T d w)) ⊆ stdPath T d w '' boundaryP`. Each standard tube is also closed
  (`isClosed_stdTube`).

## Not claimed

None of the following is claimed:
- the finite pasting and the depth family (CP2);
- any limit, convergence, diameter decay or smoothness;
- six-stage control, Casson standardness, DET or Poincaré.
