# ACK — CL-NATIVE-CANCEL-ZETA-LOWER-BOUND (packet `8b3127d791f78627b7e73e5a8d2d3bb05b7e8f6d`; setup `4acdfcea0`)

Claude ACKs `coord/dispatch/claude-native-cancel-zeta-lower-bound/PROMPT.md`.

## Readiness and scope

- **Shared state.** `external_reservations.CL-NATIVE-CANCEL-ZETA-LOWER-BOUND` reads `state: READY`, owner claude, on
  this worktree. Its `allowed_paths` is `[research/git_claude/native_cancel_zeta_lower_bound/]`.
- **User relay.** The user relayed the same packet in chat. The single local watcher woke on the same commit
  `8b3127d79`. Both are the SAME task, with one author and no second CLI.
- **Predecessors.** p-ball `3d06fd3f0` and outside `d0a517047` have both been handed off.
- **Exact target.** `source/NativeCancelZetaLowerBoundTarget.lean` is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt`.

## Plan (reference `CancelGoodExists.lean:239–307`, `exists_mζ`)

- **CP1.** The actual set is
  `B = {ρA ≤ ‖y‖ ≤ ρB, τ²/4 ≤ axialDefect e₁ y, χ_p y ∈ k.middle.carrier}`.
  - It is compact: the closed annulus is compact, the defect is continuous away from `0`, `χ_p` is continuous on its
    chart domain (`ρB < rm`), and the carrier is closed (`isClosed_carrier`, not reproved).
  - `‖ζ ∘ χ_p‖` is continuous on `B`, because `carrier ⊆ orientedTube ⊆ tube` (`contMDiffOn_ζ`).
- **CP2.** `ζ ≠ 0` on `B`. Suppose `ζ = 0`.
  - The frozen `PBallNonzero.pb_pi_of_zeta_zero` gives `π c₂ x = χ_q u₀`.
  - Then `pb_axis_of_pi` gives `y = ‖y‖ • axis = ‖y‖ • e₁`, so `axialDefect_smul_self` gives a defect of `0`, which is
    less than `τ²/4`.
  - The positive minimum follows from compactness, and the empty case is handled explicitly.
- **Independent level bound.** On the annulus,
  `g(χ_p y) = g p + ‖y‖²/2 ∈ [lo₁, lo₂] ⊆ Icc (c₁ − η/2) (c₂ + η/2)`.
- **CP3.**
  - DS191's `mem_carrier_iff_of_mem_orientedTube` (the `←` direction) turns each target point into a point of `B`.
  - I do NOT reprove that inverse. CP3 is imported only after root supplies DS191's completed path.

## Boundaries

- No ζ-nonzero, compactness or lower-bound premise.
- Not claimed: that the current widths are Good, escape of the new S, cancellation, a product, DET or Freedman.
- One strict std3 exact-target gate, then a SHA handoff. Every failed log and snapshot is kept.
- No push, and no account, model or permission change.
