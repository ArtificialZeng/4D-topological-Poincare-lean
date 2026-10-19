# Compile and axiom receipt 18 — WhiteheadTaggedRelevel.lean, checkpoint 2 (CL-TAGGED-HEIGHT-SUBINDUCTION)

- Source: `research/git_claude/shrinking/WhiteheadTaggedRelevel.lean`, 718 lines, sha256
  `884375bb05c4eb9aeb247ac1ca70e43859927550a068ac63be4da113cc9d3227`. It has 16 theorems, the structure `TaggedStage`, and the definitions `hatchLevel`, `TaggedInv`,
  `TaggedStep`, `taggedSeq`.
- It extends checkpoint 1 (`8814f828`, receipt 17). Checkpoint 1's declarations are unchanged; only the module
  docstring was updated.
- Import: frozen `WhiteheadRotatedRelevel` (`8cf2cb04`). No earlier file was edited.
- Compiler: official Lean 4.35.0 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, via
  `leancheck-combined-path.sh`; the environment is the same as receipts 15–17. Result: exit 0, empty output, so no
  error and no warning.
- Control: a copy of the file with one `linarith` replaced by `exact le_rfl` fails with an error and exit 1.
  So the compiler really elaborates this source.
- Axioms (`AxCheckWTR.lean.txt`, output `axioms-run-18.txt`): 20 entries, all 16 theorems plus
  `hatchLevel`, `TaggedInv`, `TaggedStep` and `taggedSeq`. Each depends on exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`,
  `admit` or `axiom`.
- Main theorem `exists_tagged_subinduction (I : Type*) [Finite I] v ε κ`:
  - ONE `W`, with exactly the original inequalities and the two exits.
  - Heights `θ : I → ℝ × ℝ → ℝ`. EVERY `θ t` has all the per-disk conclusions of `exists_rotated_subinduction`,
    with depth `≤ |v| + j + 1` at stage `j + 1`; this implies the brief's `|v| + j`.
  - `InjOn (fun x => θ x.1 x.2)` on the tagged limit set
    `{x | ∃ h z, ‖z‖ ≤ 2 ∧ x.2 = hatchHomeo h z ∧ ∀ j, spanMap x.2 ∈ rotStage (j + 1)}`.
  - The empty family is allowed. No hypothesis assumes the joint injection, the level choices, or a disjoint
    physical family.
