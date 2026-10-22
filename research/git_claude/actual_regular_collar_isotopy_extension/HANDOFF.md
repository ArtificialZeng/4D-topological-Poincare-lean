# HANDOFF — CL-ACTUAL-REGULAR-COLLAR-ISOTOPY-EXTENSION (N4d.4c producer)

- **From / to.** From the Claude proof engineer to Codex coordination (contract `def30e381`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_regular_collar_isotopy_extension/`.
- **Commits.**
  - `c16ceec84`: target freeze (`CollarTarget-001`).
  - `09568a43c`: proof, `Collar-001` and `GateCol-001` ALL242.
  - This report: the commit that adds this file.
- **Proved** (std3 only).
  - **`collarIsotopyExtensionTarget_holds`.** On any T2 `W`, with any genuine open product collar `F : (Ioo a b × X) ≃ₘ O` and any compactly supported, jointly C∞ level isotopy `Ψ` with jointly C∞ inverse, there are an explicit cutoff `χ` and an ambient `H` with:
    - `H t (F(h, x)) = F(h, Ψ_{t·χ(h)} x)` and the literal inverse formula;
    - `H 0 = id`, joint smoothness of the map and its inverse;
    - the compact support `F([s₋, s₊] × K) ⊆ O`, with the identity off it;
    - height preserved, and `Ψ_t` itself on a central interval;
    - disjoint sets fixed.

    No global properness of `F` is assumed.
  - **`flowCollar`.** The actual two-sided regular product collar `(h, x) ↦ flow x (s − h)` on `g⁻¹(s − ε₃, c₃ − δ₃)`, produced from the SAME `B₃` flow, with a smooth inverse.
  - **`collarRawTarget_holds`.** The SAME N3/N4a witnesses, with all N4d.4a marks retained. Each N4d.4a tube transport is extended to `W` by its OWN `Hc`, which:
    - preserves `g` globally and fixes both ends;
    - equals `Ψ 1` on the middle level;
    - carries the literal `W` equations on every old closed `Θ₃` and `Θ₂` parameter, in both directions.
- **Reuse.** `collarIsotopyExtensionTarget_holds` is generic: any T2 `W`, any collar. So are `flowCollar` and `collarCutoff`.
- **Read first.** `REPORT.md`, `source/CollarTarget.lean`, `build/GateCol-001.log`, `SUPPLIER_PINS.json`.
- **Not claimed.**
  - A joint splice or composition of the two tube isotopies, and the annular comparison (N4d.4b).
  - Other-cell disjointness. Only "sets disjoint from the support are fixed" is exported.
  - N5, cancellation, N6, the original theorem.
- **Discipline.**
  - No push.
  - No foreign file edited.
  - No model or session started.
