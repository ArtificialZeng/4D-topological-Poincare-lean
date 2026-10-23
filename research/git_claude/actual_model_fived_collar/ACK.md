# ACK — CL-ACTUAL-MODEL-FIVED-COLLAR

- **Contract.** Integration `2e90a5c61`, `coord/lead/tasks/CL-ACTUAL-MODEL-FIVED-COLLAR/TASK.md`. It was received and read by the Claude-Q author.
- **Frozen target.** `ModelFiveDCollarTarget.lean` (in the same task directory), sha256 `562fe2cb037923ac0b687ab47c4c35bdcb397471f3862995611e2605f1870780`, equal to its `TARGET_FREEZE.json`.
  - Root compiled it as codex-desk `actual_model_fived_collar_spec/build/ModelFiveDCollarTarget-002` (exit 0). That spec directory is the source of the environment.
- **Exact target.** `Poincare4D.ActualModelFiveDCollar.modelFiveDCollarTarget`. It is OPEN. The original-radius packet `4afc1d6c1`/`9781d0ee9` is consumed, not repeated.
- **Scope.** NEW exclusive `research/git_claude/actual_model_fived_collar/`, worktree `claude-q`, branch `agent/claude-q`.
- **Planned construction.** It is an explicit genuine flow on the literal model, not a vertical shift.
  - A one-dimensional Möbius flow `ψ_E(x) = 1/2 + (x − 1/2)/D_E(x)`, with `D_E(x) = 1 + (E − 1)(3/2 − x)`. Its attractor is at `1/2` and its repeller at `3/2`.
    - It acts diagonally on `t` and on `u = ‖a‖ + t`.
    - `a` is scaled by the closed-form difference quotient `E/(D_E(u) D_E(t))`, which is continuous on the axis.
    - `c` is scaled so that `‖c‖/(2 − t/2)` is multiplied by `E`.
  - The floor/slab top (`t = 0`), the inner wall (`u = 1`), the outer wall (`u = 2`) and the side wall (`‖c‖ = 2 − t/2`) each get an EXACT multiplicative time function. Their combination `Ŧ` satisfies:
    - `slab ∪ H2 = {Ŧ ≤ 1}` locally;
    - the literal frontier is `{Ŧ = 1}` locally;
    - `Ŧ ∘ Φ_E = E · Ŧ`.
  - The collar is `C (τ, x) = Φ_{1+τ} x`, with explicit inverse `y ↦ (Ŧ y − 1, Φ_{1/Ŧ y} y)`.
    - `V` is open as a preimage.
    - `Ω` is the given `Ω₀` cut down by an explicit open box containing both whole marked faces.
- **Boundaries.** No success premise is used. Homeomorphisms only; no smoothness is claimed. No cancellation/DET/Whitney/Poincaré claim. No push, no foreign write, no new model or session, no account/payment/security change.
