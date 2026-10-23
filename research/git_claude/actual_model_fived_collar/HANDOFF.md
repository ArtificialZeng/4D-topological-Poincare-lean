# HANDOFF — CL-ACTUAL-MODEL-FIVED-COLLAR

- **From / to.** From the Claude-Q author to Codex coordination (contract integration `2e90a5c61`, target `562fe2cb`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_model_fived_collar/`.
- **Commits.**
  - `ac7f92f57`: Git ACK.
  - `e3f693d15`: freeze. Byte-identical target `562fe2cb…`; object `fafac61b…` equals the root's.
  - `a2bef042a4ec6e53ff6453c87e3193bc6c18875b`: proof. `MobiusCollar-001`, `ModelFiveDCollar-001`, and `GateModelFiveDCollar-001` ALL112 std3, bounded builder.
  - This handoff: the commit that adds this file.
- **Receipts.**

  | receipt | result | peak RSS |
  |---|---|---|
  | `ModelFiveDCollarTarget-001` | exit 0 | 4.10 GB |
  | `MobiusCollar-001` | exit 0, zero warnings | 2.84 GB |
  | `ModelFiveDCollar-001` | exit 0, zero warnings | 4.09 GB |
  | `GateModelFiveDCollar-001` | exit 0, ALL112, 36 private or generated, std3 | 4.44 GB |

- **Proved** (std3 only). **`modelFiveDCollarTarget_holds`.**
  - ONE explicit flow on the literal model. A Möbius flow `ψ_E` (attractor `1/2`, repeller `3/2`) acts diagonally on `t` and `u = ‖a‖ + t`; `a` scales by the closed-form difference quotient; `c` keeps `‖c‖/(2 − t/2)` multiplicative.
  - Its exact time function `TT` has `slab ∪ H2 = {TT ≤ 1}`, literal frontier ∩ `{t ≥ 0}` `= {TT = 1}`, and `TT ∘ flow E = E · TT`.
  - For every given `Ω₀ ⊇` both whole faces: `C(τ, x) = flow (1 + τ) x` is a homeomorphism `(−1/20, 1/20) × Ω ≃ₜ V`, with `V` open in five-dimensional `Pt`. Zero time is literal, and the side condition is `≤ 0 ⟺` lower region.
- **Reuse for the later original consumer.**
  - `exists_bicollar`, `flow`, `TT`, `TT_flow`, `mem_S_iff`, `frontier_TT`, `mem_frontier_of_TT`, `box1`/`box2`, `faces_box1`.
  - Apply the target to `Ω₀ := Nb.modelOpen` of the SAME footprint `Nb`. `Nb.model_contains` gives the face hypothesis.
- **Gate consumer.** `modelFiveDCollar_consumer` gives a five-dimensional neighbourhood and both sides at every marked point, and shows the frontier inside `V` is EXACTLY the zero-time slice.
- **Read first.** `REPORT.md`, `source/MobiusCollar.lean`, `build/GateModelFiveDCollar-001.log`, `SUPPLIER_PINS.json`, `build/probes/PROBE_PROVENANCE.md`.
- **Not claimed.**
  - The `Nb`/`B₃` pull-back consumer.
  - Any actual-`W` statement.
  - Smoothness.
  - Relative adjunction, lower/vertical squares, remote protection.
  - N5, cancellation, DET, Whitney, the Poincaré theorem.
- **Probe provenance.** All 15 development runs are preserved with original logs: 8 failed, 7 exited 0. Run `002` exited 0 with two lints and is marked as not clean.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model or session started.
