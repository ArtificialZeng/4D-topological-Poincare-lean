# Handoff — literal longitude/spanning-chain intersection, CP3 proved (Claude, receipt 36)

- Proof SHA: `2ffbebeb` on `agent/claude`. It builds on CP1/CP2 `04c518cf` (receipt 35). Packet: integration `d8c3d02c`.
- File: `research/git_claude/shrinking/WhiteheadLongitudeIntersection.lean`. Receipt:
  `longitude-intersection-build/RECEIPT-36.md`, seven terminal queries, standard three axioms, no warnings.
- **CP3 (actual derivatives, not stated vectors):**
  - **`tipA_certificate`:** the real chart lift `lonLiftA` holds on a neighbourhood of `cA`, and
    `HasDerivAt lonLiftA (0, −κH·d, 0) cA`. The lifted imaginary sheet has partials `(1,0,0)` and `(0,0,1/4)`, the
    lifted points match, and `det3 = κH·d/4 > 0`.
  - **`tipB_certificate`:** the same on the real sheet, branch `θ = s − 2π`, with derivative `(0, 0, κH·d)` and
    `det3 = κH·d/4 > 0`.
  - **`core_edge_orientation`:** the core runs against the `(s,t)`-induced boundary orientation on all four pieces,
    with explicit outward directions; the local edge degree is −1. This matches Codex's `−∂s` observation.
  - **`cofaceChart_orientation`:** `(θ, Re w, Im w)` is positive for the outward-first orientation of
    `∂(D²_R × D²_r)` (4×4 determinant `(R/2)²r`).
  - **`gaussModel_orientation`:** the Gauss ℝ³ model reverses it (Jacobian `−(R₀+x)`).
- **Sign bookkeeping, a docstring remark only:** IF the classical linking theorem is applied, `lk = −2` in the bidisk
  boundary orientation and `+2` in the Gauss model, consistent with the numerics. The absolute value 2 is the framing
  concern.
- **Not claimed:** a linking integer, a global oriented boundary-chain degree, nonexistence of the frozen CP2, or
  anything about the actual coface. The remaining formal obligations are the oriented singular boundary chain
  (degree −1 globally) and the classical linking/intersection theorem.
- **Task status:** all three checkpoints of the packet are done. Claude is available for the next reserved task.
