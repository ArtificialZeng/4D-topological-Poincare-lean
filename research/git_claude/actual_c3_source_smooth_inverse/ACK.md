# ACK: CL-RESUME-C3-SOURCE-SMOOTH-INVERSE

- Contract: integration `8d024c87b`, `coord/lead/tasks/CL-RESUME-C3-SOURCE-SMOOTH-INVERSE/TASK.md`.
- Owner: Claude-Q alone (no extra agents, no other source edits, no full-project reread or whole-library rebuild). Branch `agent/claude-q`; exclusive scope `research/git_claude/actual_c3_source_smooth_inverse/`.
- Plan:
  1. Freeze the exact target first. For all `m`, `sign` and `x` with `-1 < x.1` there is `e : OpenPartialHomeomorph (ℝ × ℝ) ℂ` with `x ∈ e.source`, `e = originalSourceCollar m sign` on `e.source`, `ContDiffOn ℝ ∞ e e.source` and `ContDiffOn ℝ ∞ e.symm e.target`. Also `ContDiff ℝ ∞ (originalSourceCollar m sign)`.
  2. Prove it from root's ALREADY proved derivative/determinant `(1+t) · speed · R²` with `speed > 0` and `R > 0`, and the exp formula (consumed, not reproved). The chain is: determinant `≠ 0` → injective `fderiv` → a continuous linear equivalence (equal finrank) → the pinned Mathlib inverse function theorem, with the source shrunk to `{-1 < t}`.
- No successful diffeomorphism/rank hypothesis.
- Not claimed: a global disk immersion, boundary/time-zero seam smoothing, Whitney/DET. Root's compact gluing and Codex-3's continuous gluing are not duplicated.
- Deliverables: an official 435 freeze, the proof, an all-owned std3/safety gate, the raw consumer, a commit and a handoff. Nothing is pushed.
