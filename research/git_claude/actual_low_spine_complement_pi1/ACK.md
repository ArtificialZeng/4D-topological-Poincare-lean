# ACK — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1

- Contract: integration `b98079a37`, `coord/lead/tasks/CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`. The previous task, `7dd3b6a1a`/`9434c0705`, is complete
  and consumed by root `efd6f18ad`/`9a133357c`.
- NEW exclusive scope: `research/git_claude/actual_low_spine_complement_pi1/`.
- Goal: Freedman 1982 Lemma 4.1 (printed pp. 387–388). The literal inclusion `T₃ − C₁₋₂ → T₃ − C₁` induces a `π₁`
  isomorphism at EVERY basepoint.

## Objects (existing, not redefined)

All from `Poincare4D.ThreeStageMeridian`, claude `fc2b4231c`:
- `threeStagePrefix T`: the UNFILLED corrected `BlockUnion` prefix, depths 0–2;
- `lowSpine T`: the depth-0/1 cores together with the actual SDR attachment cylinders;
- `coreImage T 0 (rootVertex T)`;
- `ThreeStageLowSpineComplement T`.

No capped `Windows.Window` is used, no cylinder is deleted, and no topology is chosen.

## Target, frozen before any proof

- `lowSpineRootInclusion T : C(ThreeStageLowSpineComplement T, ↥(threeStagePrefix T \ coreImage T 0 (rootVertex T)))`.
  It is the identity on quotient points. Well-definedness is proved inside the Target from the literal union in
  `lowSpine`; it is not a premise.
- `lowSpineNonemptyTarget`: under `NoTerminalVertices`, the complement is nonempty. This must be SUPPLIED, not left to
  vacuous quantification.
- `lowSpineSurjectivityTarget` / `lowSpineInjectivityTarget`: separately named checkpoints, at EVERY actual `x`.
- `lowSpineComplementPi1Target`: nonemptiness together with bijectivity at every `x`, in the contract's exact shape.

There is no target-π₁, free-basis, successful homotopy, geometric dual, zero-framing or complement-equivalence premise.

## Route (author's choice; it may change with evidence)

1. **Root collar.** Use the actual root mapping-cylinder chart `positiveRay` (open embedding onto the root core
   complement, my `f83202f09`). Push the root collar time to 1. This gives a strong deformation of `X = T₃ − C₁` onto
   `X₁` (the root positive boundary plus depth-1/2 blocks), and it preserves `Y = T₃ − C₁₋₂`.
   - The attachment cylinders are root rays over the tube cores, so `S ∩ X₁ = ⋃_w C₂(w)`: compact, disjoint, and
     each inside its own child block.
   - Surjectivity and injectivity then reduce to child-local statements on `X₁`, with explicit basepoint tracks.
2. **Surjectivity.** Replace segments locally in the child block interior `B_w − PB_w`, which is open in `X₁`. This
   needs local π₁-surjectivity of `B − C → B` and path-connectedness. The candidate source is the existing
   pinched-interval homotopy type (`FiniteKinkHomotopyType`) together with an explicit pushoff of its graph.
3. **Injectivity.** Two candidates are under evaluation:
   - general position of a null-homotopy disk against the child cores, in the actual mapping-cylinder normal
     coordinates. Each isolated intersection gives a meridian. Each meridian is null in `T₃ − C₁₋₂` by the already
     proved CP2 (`lemma41_meridian_filling`, `160623043`, NOT re-proved). The small disks are refilled;
   - van Kampen with the actual kernel computation.

Meridian nullity alone is NOT claimed to give the isomorphism. The comparison step is the task.

## Discipline

- Environment: the claude `actual_three_stage_meridian` LEAN_PATH VERBATIM (environment sha256 `40494ded…`, committed
  `fc2b4231c`), with own objects prepended. Root-lineage objects are appended only if needed, with a byte-identity
  check for shared modules.
- Freeze the Target/Raw with an official 4.35 compile BEFORE any proof. Failed probes are retained.
- Final gate: all-owned std3/safety plus the exact raw consumer. No sorry, admit, sorryAx, new axioms, unsafe or
  hidden successful inputs.
- If the whole theorem is not closed, I deliver compiled substantive partial surjectivity/injectivity with exact
  remaining obligations.
- No new model, no foreign edits, no push. Root owns compression spheres and dual incidence. Changed `C_j`, Casson
  moves, 4.2–5.1, framing and DET are open, as is the original theorem.
