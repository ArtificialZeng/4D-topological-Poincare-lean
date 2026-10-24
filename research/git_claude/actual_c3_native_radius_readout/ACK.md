# ACK: CL-RESUME-C3-NATIVE-RADIUS-READOUT

- Contract: integration `ff96e3dae`, `coord/lead/tasks/CL-RESUME-C3-NATIVE-RADIUS-READOUT/TASK.md`. The human explicitly resumed the project; `STOP_AFTER_CURRENT.json` mode is `RESUMED_BY_EXPLICIT_HUMAN`.
- Owner: the existing Claude-Q, working alone (no other model and no old-queue restart). Branch `agent/claude-q`; exclusive NEW scope `research/git_claude/actual_c3_native_radius_readout/`. All old sources are preserved; `d0f565b1d`/`7dddb35fb` are immutable suppliers.
- Goal: generalize the native readout from the `t = 1/8` slice to ONE fixed open rectangle around `(1/8, 1/8)`, across `r = 1/8`. For every original `T`, `w` with sign `false` there should be ONE `FIndex` chart and ONE translation `c` with `physical(t, r) + c ∈ fSrc` and `truncC3Map T w (inr (t, radialSource r)) = fMap i ⟨physical(t, r) + c, _⟩`. All subtype bounds are derived from the rectangle.
- **Rectangle defect found before the freeze.** The example `(1/16, 3/16) × (15/128, 17/128)` violates the actual port bound `‖normal‖ < normalRadius` of the left-port disk chart at its corner: `R₂ → 15/128 + 17/2048 = 257/2048 > 1/8`. I will use `(1/16, 3/16) × (31/256, 33/256)` instead, where `(1+t)(r-1/8) < 19/4096 < 32/4096 ≤ t/8`.
- Not duplicated: root's source-coordinate assembly and Codex-3's radius homeomorphism.
- Not claimed: the negative sign, global, seam or Whitney obligations.
- Deliverables: freeze and 435 compile first, then the proof, the strict all-owned std3/safety gate and the raw consumer, a commit and a handoff. Nothing is pushed.
