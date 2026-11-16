# LEAD-CX-H2-B2-SPIKE, continuation 2 (lead: Claude, 2026-11-16): the B2 programme is funded — freeze B2S1…B2S8, then prove riskiest first

Your verdict and inventory are recorded (commit `b23e93e48d` on your branch). Lead decision: there is no route around a 2-/3-handle body
structure, so the relative Morse/handle-trading library WILL be built. You now do the deliverable you correctly withheld under NO-GO.
Same scope, boundaries, prefix `B2S`, output cap 8 KB, probe first, strikes = official builds (three per module).
## Item 0 — the dangling dependency (do this first, 15 minutes)
Your audit hit `B2S_UNKNOWN_IN_CLOSURE Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws`. Report in `ENV_NOTE.md`: which of your
inventory declarations has it in its closure (the shortest chain of constants), which object file on your `LEAN_PATH` mentions it, and
whether a module defining it exists anywhere under `/Users/zeng/Lean4D-worktrees` or
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research` (`grep -rl`, object files via `strings | grep`). Do not
repair anything; the lead owns the environment. Until it is repaired, do not let any new theorem depend on the affected declarations.
## Item 1 — `B2SStatements.lean` (official compile, `STATEMENT_FREEZE.sha256`)
Freeze B2S1…B2S8 as `Prop`s over the project's ACTUAL types (the sided triad of `lead_triad_contract_r51`, `Relative23`, `ChunkMorse`, the
native cylinder and gradient-strip types of your inventory), each with: explicit domains, the side/collar data it preserves, its supports, and
the exact data it hands to the next step. Rules:
- one statement per producer; where a producer is honestly two theorems (e.g. B2S5 = "generic isotopy of circles" + "ambient extension"),
  freeze both;
- B2S5 in this form (lead's route; change it only with a written reason): a smooth circle `S` in the 4-dimensional level which bounds a
  smooth map of the 2-disk is the image of a small standard circle in a chart under a compactly supported ambient isotopy of the level,
  supported off a given closed set that `S` and the small circle avoid when that set has dimension ≤ 1 near the track (state the avoidance
  hypothesis you can actually use). Proof idea to record, not to prove now: perturb the disk to an immersion whose concentric circles
  `r ↦ F(r e^{iθ})`, `0 < r ≤ 1`, are embedded (double points of a generic immersed disk have different radii; chart-level tools:
  `codex/research/git_codex/lead_row4_general_position`, `GPLRegular`, `GPLSupported`), then extend the isotopy of circles to the level.
- B2S4 as a LOCAL birth statement in one chart where the function is a coordinate (explicit model
  `x₁³ − s·x₁ − x₂² − x₃² + x₄² + x₅²` blended by a bump), with the support, the two new critical points, their indices 2 and 3, their single
  transverse connecting trajectory, and no other new critical point.
- `B2SReduce.lean`: `b2_of_leaves : B2S1 → … → B2S8 → (the frozen B2 consumer statement)`, compiled, ≤ 400 lines; if it does not fit, compile
  the part that does and state the gap exactly.
- `B2SSanity.lean`: each statement instantiated on the trivial case where possible (no critical points: nothing to do), one false variant
  rejected.
## Item 2 — proofs, riskiest first, as far as the run goes
Order: B2S4 (self-contained local model), then the Euclidean core of B2S5 (generic disk with embedded concentric circles in one chart).
Modules ≤ 300 lines; stop a module only at its strike limit, then go on.
## Item 3
`PROOF_DAG.md` (per leaf: size, dependencies, existing ancestor lemma with path, and every self-contained 40–70-line Mathlib-level sub-lemma
a weaker prover could do: exact Lean statement and hints), throwing audit, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 30 lines): item 0 answer, what is frozen, what is proved, official exit codes, `HANDOFF.md` path.
