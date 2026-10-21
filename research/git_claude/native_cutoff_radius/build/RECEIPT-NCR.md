# RECEIPT — CL-NATIVE-CUTOFF-RADIUS (root dispatch `0c4e981160a1d612751dd1da1ae59a7557470929`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_cutoff_radius/`; ACK `ded2f17b6`.

## Read-only original

Codex `native_relative_critical_swap/ActualNativeTrajectoryCutoff.lean` was committed at `4605ecf75`. Its blob
`96075940950b8d602d7598fdd50cef550ea4813d` equals the working tree, and its object is in that scope's `objects`. It
is ported, not edited and not imported into the new statement's proof. The gate imports it only to compare binders.

## Runtime

- Official Lean 4.35.0.
- `compile-ncr.sh` (sha256 `d26f394200e21aece2fb89f4d320acb514995c1cc45419124b716822293ac598`) sets `LEAN_PATH` to this
  scope's objects followed by the exact native `environment.json` `LEAN_PATH`.
- Self-watchdog: build 8 s and gate 6 s, peak RSS < 3.8 GB.

## Source

| file | sha256 | compile |
|---|---|---|
| `NativeTrajectoryCutoffRadius.lean` | `acd5c657852000391515823855683089c435f5bd05dc4bdf2bcb61b6933b7f3b` | exit 0, no messages (`build/compile-NativeTrajectoryCutoffRadius.txt`) |

`build/diff-vs-original.txt` shows the only changes:
- the name;
- the conclusion: `∃ μ ρ` with the radius bounds, the clauses on the `ρ`-balls, and the whole-`throughBall`
  clauses;
- the final `refine` and the two ball bullets;
- two added `throughBall` bullets;
- the module docstring and the sub-namespace.

## Strict ALL-owned gate (`build/GateNCR.lean.txt` → `build/gate-NCR.txt`, exit 0)

```
MODULE	NativeTrajectoryCutoffRadius	7
COUNT	7
STD3	#[propext, Classical.choice, Quot.sound]
HYPOTHESES-EQUAL	all 29 binders
```

- Every one of the 29 hypothesis binders is structural or reducible-defeq to the frozen original. Six differ only by
  the per-module private Prop instance `fiveIsManifold`.
- `CutoffRadius.exists_native_trajectoryCutoff_with_radius` depends on `[propext, Classical.choice, Quot.sound]`.

## Not claimed

Lowering or cancellation of critical points, admissible Morse data, collars, Whitney/DET, a product, Poincaré.

## Band checkpoint: amendment `3b6375e8c`, the PRIMARY lowering input (`NativeBandTrajectoryCutoffRadius.lean`)

- **Port.** The faithful native port of reference `Cancellation/Setup/Isolate.lean` `exists_trajectoryCutoff'`
  (554–~845), on the actual `W`, `D` and `F`, with no Boundaryless.
  - The native global proof's structure and helpers come from Codex `4605ecf75` and my `23dc99271`.
  - The reference contributes the band modifications: filtered `K₀`/`K₁`/`A₀`/`A₁`; `hcU` and `hcε'` derived
    from `hsep`/`hcε`/`hcne`; `r₁` for out-of-band critical points; the band `hcover` case analysis through
    `hsep` and the native flow-level bounds.
  - Added: the native physical-boundary zero clause on the band, and in-band `throughBall` values.
- **Source.** sha256 `9d244865df6e5a6e26a80e06c26ba4c645821dde22e746c5f9cf0bed6434e1de`.
- **Compile.**
  - Attempt 1 (`build/compile-NativeBandTrajectoryCutoffRadius-attempt1.txt`) failed. A hypothesis-side
    `simp only [… Subtype.exists …]` also unfolded the `CappedCylinder` subtype. It was fixed with the native
    `mem_iUnion.mp` destructuring.
  - Attempt 2: exit 0, no messages, 8 s (`build/compile-NativeBandTrajectoryCutoffRadius.txt`).
- **Gate.** `build/GateNCRB.lean.txt` → `build/gate-NCRB.txt`, exit 0:
  ```
MODULE	NativeBandTrajectoryCutoffRadius	8
COUNT	8
STD3	#[propext, Classical.choice, Quot.sound]
  ```
  `CutoffRadius.exists_native_band_trajectoryCutoff_with_radius` depends on `[propext, Classical.choice,
  Quot.sound]`.
