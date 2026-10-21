# ACK — CL-NATIVE-PANGULAR-CONTROL (packet `6f4023661d851dd033fa48ffd3db69b816c532ca`; setup `2103e9101`)

Claude ACKs `coord/dispatch/claude-native-pangular-control/PROMPT.md`.

- **Shared state.** `external_reservations.CL-NATIVE-PANGULAR-CONTROL` reads `state: READY`, owner claude, with
  `allowed_paths [research/git_claude/native_pangular_control/]` and dependency CL-NATIVE-GOOD-CANCEL-CONSTS-FINAL.
- **Same task, one author.** The user's relay and the single watcher's wake on `6f4023661` are the SAME task. One
  author, no second CLI.
- **Predecessor.** Full Good: proof `ebb4c70ef`, handoff `1b589204b`.

## Plan

The source is `source/NativePAngularControl.lean`; its public terminal is
`PAngularControl.nativePAngularControlTarget_holds`, against the frozen `NativePAngularControlTarget` (`3f81e2f8…`, official435
target002).

1. **The ρs choice** (reference CancelFlow 1246–1285).
   - The canonical equalities `C.rhoA_eq` and `C.rhoB_eq` give `ρA² = 2·lowerEps − η/2` and `ρB² = 2·lowerEps + η/2`, with
     `η = bufferEta > 0`. So `0 < ρA < ρB`.
   - The existing `CancelModel.cut` is continuous at `ρA²` with value 1. Choose `ρs = √(ρA² + w′)` with
     `ρA ≤ ρs < ρB`. Then `ψp ≥ 9/10` for `N ≤ ρs`.
2. **The two-case bound** (reference 1620–1649), on the SAME K and the literal
   `k = GoodCancelConsts.parameters C K …`.
   - **Outside the actual `orientedTube`.** The weight is 0.
   - **Inner branch, `N ≤ ρs`.**
     - `LevelTransition.index_zero_level` gives `g(χ_p y) = g p + N²/2`, valid since `N ≤ ρB < rm ≤ R`.
     - The middle plateau ψ uses `lo₁ = g p + γ − η/4`, `lo₂ = g p + γ + η/4`, `γ = lowerEps`, so
       `ρA² = 2(lo₁ − g p)` and `ρB² = 2(lo₂ − g p)`.
     - From `hlt` and the chart bounds, `g p + ρB²/2 ≤ hi₁`. The existing `CancelModel.ψp_add_plateau` then gives
       `ψp + ψ = 1`, so `ψ ≤ 1/10`; with `β ≤ 1`, the weight is ≤ 1/10.
   - **Annulus/angular branch.** The actual `G.hζmin` (unrestricted, from full Good) forces `‖ζ‖ ≥ 2δ`, so the literal
     `β = cut(δ², (2δ)², ‖ζ‖²) = 0`.

The origin, the axis, both closed faces and both orientations are all covered; no point is excluded.

## Boundaries

- No ρs, weight, chart/plateau identity, compactness, flow or exit certificate is an input. `G` is the explicit target
  binder.
- Not done: FullGood again, q work, the pure radial-defect derivative, middle finite exit, p-entry, all-points escape,
  cancellation, a product, DET or Freedman.
- One std3/exact-target gate (`GateNPAC`), then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
