# Receipt DD-CP2a — CL-ACTUAL-DEPTH-DESIGN: the finite-depth family on the root boundary sphere

- Root dispatch `8bac9e4f6`. This is the consumer form of CP2 (`a22f5fa46`). It states the family on the ORIGINAL tree
  cofaces `nodeEmbedding T d w (cofaceParam _ a)`, in the root handle's boundary sphere. It is a 3D boundary statement
  only and does not touch root's 4D filling `d3689ad25`.
- Source: `research/git_claude/depth_design/DepthRootLift.lean`, 223 lines, sha256 `21d1eb79c6f7ee0ab2f225d0406b41ec73a08f11d043f93ca5dc8f0cbd96818f`.
- Official Lean 4.35.0 (`compile-dd.sh`): exit 0, empty log (`build/compile-CP2a-DepthRootLift.txt`).
- **Strict owned gate** (`build/DepthGateCP2a.lean.txt`, `build/gate-CP2a.txt`; exit 0). It throws on a nonstandard
  axiom set, an owned axiom, unsafe, partial or implementedBy, and passes with `COUNT 21`. Terminal `#print axioms`
  gives `[propext, Classical.choice, Quot.sound]` for `exists_lift`, `actualPoint_eq` and `rootDepthDesign`.
- Controls (`build/ControlCP2a.lean.txt`, `build/control-CP2a.txt`; exit 1). All three fail semantically:
  1. The lift is claimed for a `G` not known to fix the boundary torus.
  2. An original depth-one coface point is claimed to be its standard point.
  3. The uncorrected all-depth pointwise statement is claimed from the family. The deepest-level law does not give it.

## Proved

- **`exists_lift`**: a parameter homeomorphism that fixes the boundary torus pointwise lifts to ONE homeomorphism of
  `BoundarySphere n`.
  - On the whole attaching solid torus `{‖base‖ = outerRadius n}` it is the identity.
  - On the coattaching solid torus it is `cofaceMap ∘ G ∘ cofaceMap⁻¹`.
  - The two pieces are pasted along the explicit torus by the receipt-99 gluing.
- `actualPoint T d w a` is the original point `nodeEmbedding T d w (cofaceParam _ a)`. `actualPoint_eq` (via CP0
  `nodeEmbedding_cofaceParam`) shows it is `cofaceMap root (actPath T d w a)`. `standardPoint T d w a` is
  `cofaceMap root (stdPath T d w a)`.
- **`rootDepthDesign T`**: for every signed finitely branching `LevelTree` there are homeomorphisms `H D` of the
  root boundary sphere with the following laws:
  - each `H D` fixes the root's whole attaching solid torus (`parentOuterN`) pointwise;
  - for `d ≤ D`, every actual depth-`d` coattaching torus goes SETWISE onto its standard tube;
  - the exact original marking holds on each tube's boundary torus;
  - the deepest level is pointwise;
  - each step `H (D+1) ∘ (H D)⁻¹` is the identity off the standard depth-`D` tubes.

## Not claimed

None of the following is claimed:
- a limit, infinite convergence, or diameter decay;
- smoothness or six-stage control;
- Casson standardness, DET or Poincaré.
