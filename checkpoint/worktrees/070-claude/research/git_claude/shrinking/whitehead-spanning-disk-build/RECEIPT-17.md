# Compile and axiom receipt 17 — WhiteheadTaggedRelevel.lean, checkpoint 1 (CL-TAGGED-HEIGHT-SUBINDUCTION)

- Source: `research/git_claude/shrinking/WhiteheadTaggedRelevel.lean`, 312 lines, sha256
  `f38a515d7bd0fdba68bae619165ef8eada782d36c951865f9de5d0f45615689c`. It has 7 theorems and the definitions `hatchLevel`, `TaggedStage`, `TaggedInv`, `TaggedStep`.
- Import: frozen `WhiteheadRotatedRelevel` (`8cf2cb04`, receipt 16), unchanged. No earlier file was edited.
- Compiler: official Lean 4.35.0 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, via
  `leancheck-combined-path.sh`: Claude's `.lake/dev-objects` followed by the read-only CL-WHITEHEAD-CANTOR-EXIT
  packet `LEAN_PATH`. The olean is written to dev-objects and no dependency was rebuilt. Result: exit 0, empty
  output, so no error and no warning. It compiled on the first attempt.
- Axioms (`AxCheckWTR1.lean.txt`, output `axioms-run-17.txt`): all 7 theorems and the definitions
  `hatchLevel`, `TaggedInv` and `TaggedStep` depend on exactly `[propext, Classical.choice, Quot.sound]`.
  There is no `sorryAx`, and the source contains no `sorry`, `admit` or `axiom`.
- Content:
  - `exists_tagged_depth_one`: one common finite choice of actual exit levels for all tags at depth one. One
    injective sequence per shared hatch level, indexed by an injective `code : I × Bool → ℕ`, re-leveled per tag
    inside the open hatches. The global tagged invariant `TaggedInv k 1` follows.
  - `exists_tagged_base`: `W`, the exits and the uniform margins (clasp, `j = 0` gap-free, open box, budget),
    plus the depth-one tagged stage with boundary fixation.
  - No tag separation is imposed at depth zero.
