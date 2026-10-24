# ACK: CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING

- Contract: integration `0be1105a8`, `coord/lead/tasks/CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING/TASK.md`.
- Owner: Claude-Q alone (no additional model, no unrelated source edits). Branch `agent/claude-q`; exclusive new scope `research/git_claude/actual_c3_original_plane_rounding/`.
- Plan:
  1. Freeze the exact target BEFORE any proof. It is for every original `T`, `w` with sign `true` and every `x ∈ readoutRect`, with the native instances. There are `e : OpenPartialHomeomorph (ℝ × ℝ) ℂ` (my `collarChart`, shrunk to `readoutRect`) and `j : ℂ → ieSet` such that:
     - `x ∈ e.source ⊆ readoutRect`, and `e = originalSourceCollar m true` on the source;
     - on `e.target`, `j z = lChartDiffeo (readoutIndex) (creaseMap (smoothCrease ε) (e.symm z) + readoutShift)`, and `j` is `ContMDiffAt ∞` and `MDifferentiableAt 𝓘(ℝ, ℂ) JFour` with injective `mfderiv`;
     - `j (collar y) = lChartDiffeo (…) (creaseMap … y + shift)` on the source.
     The same `ε = 1/1024` as Codex `4dc1b8274` is used.
  2. Prove it by COMPOSING root's `roundedNativeTarget_holds` (`95c27c997`) with my `collarChart` smooth inverse (`ed67abec0`). Rank and containment are not recomputed. The derivative of the inverse is injective because `e ∘ e.symm = id`.
  3. Official 435 builds, an owned std3/safety gate, the raw consumer, a commit and a handoff.
- Not claimed: a whole-disk immersion or seams. Root's compact disk gluing is not duplicated. Nothing is pushed.
