# ACK: CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE

- Contract: integration `a6eb93bc3`, `coord/lead/tasks/CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE/TASK.md`.
- Owner: Claude-Q, same session and model, branch `agent/claude-q`. It follows my torus incidence `6ba8eb8cb`, which root consumed. Exclusive NEW scope `research/git_claude/actual_original_opposing_boundary_curve/`.
- No other scope, no new model, no push. Commits use `Claude proof engineer <claude@local.invalid>`. The OLD map's ledger is not reused.
- Consumer: Codex-4's `fixedCurveCapAvoidanceTarget_holds`. It takes finitely many fixed curves `c i : ℝ → X`, each `ContMDiff 𝓘(ℝ, ℝ) JFour ∞`, over compact `K i ⊆ ℝ`. Root will use the singleton curve `γ` on `Icc 0 (2π)`.
- Plan: freeze the exact raw target first, then prove. For the original `T`, `hT`, `w` with the native instances, set `R = (1 + t₁) * outerRadius (kinkCount 2 w)`, so that `K = OriginalExpandedDisk T w = closedBall 0 R`. For ANY `g : ℂ → ieSet T v` with `ContMDiff IPlane JFour ∞ g`, let `γ t = g ((R : ℂ) * Complex.exp (t * I))`.
  - `γ` is `ContMDiff 𝓘(ℝ, ℝ) JFour ∞` on ALL of `ℝ`.
  - `γ '' Icc 0 (2π) = g '' sphere 0 R`, with both endpoints and the whole interval. The proof uses `arg`, `norm_mul_exp_arg_mul_I`, and a `+2π` shift for negative `arg`.
  - `g '' sphere 0 R` is compact and closed.
  - The retained point `z0 = ↑(originalDiskGluing T w (originalHit T w))` satisfies `‖z0‖ < R`, from the ORIGINAL geometry: `originalHit` is the track point at time `1/8`, so `‖z0‖ = (9/8) R0 < (5/4) R0 = R`.
  - Given ONLY the original full `OriginalSingleTorusIncidence` of `g` restricted to `K` (root-produced), the WHOLE boundary image `g '' sphere 0 R` is disjoint from `E = ieMarkedChart '' unitTorus`. The incidence forces any boundary hit to be `z0`, which is interior.
  - There is no supplied image equality, curve, cap or avoidance hypothesis.
- Not claimed: that the boundary of `g` is embedded, a boundary-fixed regularisation, Whitney/DET, the theorem.
