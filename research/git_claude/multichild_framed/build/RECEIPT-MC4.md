# Receipt MC4 — CL-ACTUAL-MULTICHILD-FRAMED: the pattern form, rel boundary, in coface parameters

- Root dispatch `7ae03052c`. This is the consumer form of CP2 (`f74f3193d`) and MC3 (`baace60b6`). It does NOT
  address depth coherence.
- Source: `research/git_claude/multichild_framed/ActualMultiChildPattern.lean`, 270 lines, sha256
  `116eec8557bd2e9c2c3f1218478e0af42b349b6bbd53c803a356d60e0f52a785`.
- Official Lean 4.35.0 via `compile-mc.sh` (MC3 runtime): exit 0, empty log (`build/compile-MC4-Pattern.txt`).
- Owned audit (`build/AuditMC4.lean.txt`): `AUDIT-MC4 owned declarations=35 nonstandard=0` (`build/audit-MC4.txt`).
  Terminal `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `cofaceHomeomorph_symm_apply`,
  `restrictCoface`, `nodePattern_of_framed`, `nodePattern_of_product`, `nodeEmbedding_child_pattern` and
  `tree_nodePattern`.
- Controls (`build/ControlMC4.lean.txt`, `build/control-MC4.txt`; exit 1). All three fail semantically:
  1. The actual child pattern is claimed to be literally the standard one. It is not definitionally equal, so a
     pattern map is needed.
  2. The every-node pattern form is claimed without the window product.
  3. The restriction is claimed for a boundary homeomorphism that is not known to fix the parent torus. The
     parent-fixing law is used.

## Proved

- `CofacePart n` is the coattaching solid torus `{‖normal‖ = normalRadius}` of the boundary.
  - **`cofaceHomeomorph n : Parameters ≃ₜ CofacePart n`** is the ORIGINAL `cofaceParam n`.
  - Its inverse is explicit: `cofaceHomeomorph_symm_apply` gives `cofaceInv`, namely
    `(arg normal, (2 / outerRadius n) • base)`.
- `fix_coface` and `restrictCoface`: a boundary homeomorphism that fixes the WHOLE attaching solid torus pointwise
  preserves `CofacePart n`.
- The patterns:
  - `patternAct sign k` is the actual pattern of child `k` in coface parameters, with
    `cofaceParam_patternAct`;
  - `patternStd sign rL rN k` is the standard pattern, with `cofaceParam_patternStd`. `patternStd_eq` makes it
    explicit through `cofaceInv` of the explicit `multiTarget`.
- **`nodePattern_of_framed`**: every `MultiChildFramedStatement` gives `P : Parameters ≃ₜ Parameters` that
  fixes `Angle × sphere 0 2` pointwise, with `P (patternAct k a) = patternStd k a` for all children
  simultaneously. `nodePattern_of_product` and `tree_nodePattern` are the conditional forms: at the child signs,
  and at every node of every `LevelTree`.
- **`nodeEmbedding_child_pattern`** gives the actual tree recursion in coface parameters:
  `nodeEmbedding T (d+1) w (cofaceParam _ a) = nodeEmbedding T d v (cofaceParam _ (patternAct (T.sign d v) k a))`
  for `w = (T.children d).symm ⟨v, k⟩`.

## Not claimed

None of the following is claimed:
- compatible choices through depth;
- the τ-labelled six-stage control, radial coherence, or Thm 5.1 control;
- `FullProductExists`, Casson standardness, DET or Poincaré.
