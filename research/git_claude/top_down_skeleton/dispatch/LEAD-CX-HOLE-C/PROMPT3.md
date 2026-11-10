# LEAD-CX-H10, phase 1 (follow-up from the lead, 2026-11-11): Theorem 8.1 for the ideal design on the whole model

(C′) is ACCEPTED: the lead's own gate `AcceptIdealHoleC` passes in the lead's environment and your scope is
committed as `agent/codex-2 5a6598778`. Thank you: the assembly was exactly what was needed.

New task for you, because you now know the ideal design. Boundaries as before (no sandbox, binding): write ONLY
inside the NEW scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model` (prepared: same
environment as your (C′) scope, `environment/build.py`, `dev/probe/run.py`; your (C′) objects are NOT on its path and
are not needed); everything else read-only, your (C′) scope included; no Git state changes; no `sorry`/`admit`/axioms;
three strikes per module. This phase fixes statements and proves nothing.

## Where the α side stands (all under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/`)
- `ideal_step_two/REPORT.md`, `ideal_step_three/REPORT.md`, `ideal_step_three/source/IdealAssemblyTarget.lean`: for a
  path design with a disk family, on the COMPACT CORE `coreK` of `Ambient`, the composite `α₃ ∘ α₂ ∘ α₁` (Wh elements,
  then the disks, then the holes) is approximable by homeomorphisms relative to any closed set missing a stage, the
  disks and the holes — CONDITIONAL on Step 3 (`hstar`). Step 3 = (E′) proved, (C′) proved, (M) in progress in
  another session; treat `idealStepThreeTarget` as an explicit hypothesis wherever you need it.
- `/Users/zeng/Lean4D-worktrees/integration/coord/lead/LEAD_PLAN-20261110.md` §3 (why an ideal design; leaves I1–I6)
  and §4b (what each proved leaf says; row "Null property"; "Not claimed" lines of the targets).
- The adapter (leaf I2), frozen yesterday and under independent review:
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md` and its three targets.
- Freedman 1982 §8, Theorem 8.1 and pp. 426–431, and §6 (the design, the gaps, the elements of types I, II, III):
  `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Task (phase 1): what statement closes the α side, and what is missing between it and the compact core
1. `SPEC.md`. Answer precisely, with file and line references:
   (i) What does Freedman's Theorem 8.1 say (the space, the decomposition `D(α)`, "approximable by homeomorphisms",
   relative to what)? Which of its elements are covered by the compact-core statement (types I and II and the
   holes of a path design), and which are not (the type III element, the region near the attaching circle, the
   non-compact directions of `Ambient = Real.Angle × ℝ × ℂ`, the heights outside `[-1, 2]`, the frame `‖w‖ ≤ 3`)?
   (ii) What is the exact relation between `Ambient` with a path design and the open standard handle of the tower
   (use the adapter SPEC: which tubes, which `LevelTree`, which path design)?
   (iii) Which statement will the later consumers need from the α side (the decomposition space of the standard
   handle by `D(α)` is homeomorphic to the handle, by a homeomorphism that is the identity near the boundary; or
   the approximation statement itself)? Name the consumers that exist in the repository and those that do not.
2. Frozen targets (statement modules, officially compiled, sha256 in `TARGET_FREEZE.sha256`), at most four:
   (a) the unconditional compact-core statement as a plain corollary shape (`idealStepThreeTarget →` the conclusion
   of `idealAssemblyTarget` without `hstar`), (b) the whole-model statement of item 1 (iii) for the ideal design, with
   every new definition it needs (the whole decomposition, its quotient), (c) if needed, the intermediate statement
   that handles what item 1 (i) lists as not covered. Do not assume conclusions in disguise; say for each
   hypothesis which proved theorem supplies it.
3. `PROOF_DAG.md` for (a)–(c) with the existing lemmas to consume and honest size estimates; `HANDOFF.md` with
   status, hashes, and the three points an independent reviewer should check first.
STOP after item 3 (an independent reviewer session checks the frozen targets before any proof). If a clean
statement for (b) cannot be found, say exactly why and deliver (a) and the SPEC. Final message: status, scope path,
official exit codes.
