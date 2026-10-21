# RECEIPT — CL-NATIVE-CANCEL-ZETA-LOWER-BOUND (packet `8b3127d791f78627b7e73e5a8d2d3bb05b7e8f6d`; setup `4acdfcea0`)

- **Mathematical author.** Claude, the same single desktop writer. Worktree `/Users/zeng/Lean4D-worktrees/claude`,
  branch `agent/claude`.
- **Commits.** ACK `f983b5b3d`; CP1/CP2 checkpoint `d465b0b6b`.
- **Status.** Human expert NOT_REVIEWED. Original theorem NOT_COMPLETE.

## Read-only sources (the packet's four blocks, plus the target)

- **Reference, ported and NOT imported.** `CancelGoodExists.lean:239–307` (`exists_mζ`) and `406–446` (its consumer).
- **My frozen p-ball, IMPORTED at `3d06fd3f0`.** It supplies `pb_pi_of_zeta_zero` and `pb_axis_of_pi`.
- **`NativeMiddleField`.** `carrier`, `carrier_subset_orientedTube` and `isClosed_carrier` are used. The carrier's
  compactness is not needed, because the closed annulus already supplies it. `isCompact_heightSlab` is therefore not
  needed either.
- **DS191, IMPORTED and not reproved.** The supplier is
  `NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube`, and only its `←` direction is used.
  - It is DeepSeek's author host commit `5a112742f`, recorded in shared state as
    `SUBMITTED/EXACT_TYPED_TWO_WAY_CARRIER_READY`. It is AUTHOR_COMPILED and not independently accepted.
  - Its source `f3dddb8e5a672d3d4e055c801a19f758e398c83d640ccd8aaf9ea88c13baaf92` and object
    `7150fcd3479533e20ec883f4d8fe7bb14a743198e781b4a88d97bd9917351fcb` match its `READY_FOR_COMMIT.json`.
- **Exact target.** `source/NativeCancelZetaLowerBoundTarget.lean`, sha256 `2aeff05c…`. It is byte-identical (`cmp`)
  to the packet's `ExactTarget.lean.txt`. My rebuild `-002` reproduces root's object `b26bc564…` and log `967af453…`.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `7fbf186f…`).
- `environment/environment.json` (sha256 `77aa03b5dd49956f5f94f11917832441907a341ea9268883c8317dbd8f479f3a`).
  - Root's 652-entry `LEAN_PATH` has ONE added entry: DS191's `objects` directory, appended LAST.
  - Before adding it, all 13,246 modules shared with DS191's environment were checked: they resolve to byte-identical
    oleans.
  - DS191's own `Audit.olean` name clash cannot change any resolution, because the entry is appended last.
- Self-watchdog: every build is ≤ 31 s, with peak RSS < 4.1 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeCancelZetaLowerBound.lean` | `5bf214c669c472333c8c48e01628837a086101ccbe557fd9ce0b5468a0808c68` | `build/NativeCancelZetaLowerBound-003`: exit 0, empty log |
| `source/GateNZLB.lean` | `3f61de07fabd28607c943792c4ea0a9c3ed902a7e122fa109315a1ef4d18a94f` | `build/GateNZLB-001`: exit 0 (first run) |

The olean is not committed: `NativeCancelZetaLowerBound.olean`, sha256
`bdfb96d2d182c7e9a494fbc3e41fb311e225bb66bc548cd3ee211270f8c346cc`.

## Attempt history (all receipts and source snapshots kept)

| build | result | content |
|---|---|---|
| `-001` | exit 0, empty log | The CP1/CP2 checkpoint, source `7c4cab8f…`. |
| `-002` | exit 1 | CP3 was added, but the target name was not qualified: `NativeCancelZetaLowerBoundTargets` was not opened. |
| `-003` | exit 0, empty log | Final. |

## Gate (`build/GateNZLB-001.log`)

- The gate is all-owned and module-indexed, including private and generated declarations. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeCancelZetaLowerBound 7`, `MODULE NativeCancelZetaLowerBoundTarget 6`, `COUNT 13`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- The terminal full type is printed by `#check`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
- An independent exact `example` re-proves the target, with the explicit `T2Space` binder.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

`CancelZetaLowerBound.nativeCancelZetaLowerBoundTarget_proof [T2Space P]` proves EXACTLY
`NativeCancelZetaLowerBoundTargets.nativeCancelZetaLowerBoundTarget`. Let `k = canonicalFieldParameters … C`. There is
`m > 0` such that `m ≤ ‖k.middle.ζ (χ_p y)‖` for every `y` with:
- `ρA ≤ ‖y‖ ≤ ρB`;
- `τ²/4 ≤ axialDefect e₁ y`;
- `χ_p y ∈ k.middle.orientedTube`;
- `‖ζ‖ ≤ δ'`.

**CP1, `carrier_annulus_zeta_lower_bound`.** The set
`B = {annulus, defect ≥ τ²/4, χ_p y ∈ carrier}` is compact: it is a closed subset of the compact `ρB`-ball. The defect is
continuous away from `0`, `χ_p` is continuous on its chart domain since `ρB < rm`, and the carrier is closed.
`‖ζ ∘ χ_p‖` is continuous on `B` (carrier ⊆ oriented tube ⊆ tube, `contMDiffOn_ζ`).

**CP2.** If `ζ = 0` on `B`, then the middle oriented tube equals `C.cone.data.orientedTube`, and the frozen
`pb_pi_of_zeta_zero` and `pb_axis_of_pi` give `y = ‖y‖ • e₁`. Then `axialDefect_smul_self` gives a defect of `0`, which
is less than `τ²/4`, a contradiction. The minimum is positive, and the empty case is handled.

**Level, `annulus_level_mem`.** On the annulus, `g(χ_p y) ∈ [c₁ − η/4, c₁ + η/4] ⊆ Icc (c₁ − η/2) (c₂ + η/2)`.

**CP3.** Every target point lies in the carrier, by DS191 `←` together with `annulus_level_mem`, so it lies in `B`.

## Remaining premises and boundaries

- No new premise is added. DS191's iff is an actual supplier at AUTHOR_COMPILED status.
- Not claimed: that the current widths are Good (the reference `exists_good` reselects δ ≤ mζ/2), escape of the new S,
  cancellation, a product, DET or Freedman.
- No push, and no account, model or permission change.
