# RECEIPT — CL-NATIVE-PANGULAR-CONTROL (packet `6f4023661d851dd033fa48ffd3db69b816c532ca`; setup `2103e9101`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `e2c99aec9`.
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING.
- **Original theorem.** NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| frozen target `NativePAngularControlTarget` (`pReversalWeight`, `nativePAngularControlTarget`) | source `3f81e2f8…`, olean `dbfac632…` (PROVENANCE, target002) | the exact statement |
| full Good record `G : NativeGood C K …` (the target's own binder) | my `ebb4c70ef` | actual unrestricted `G.hζmin` |
| `CancelModel.cut`, `contDiff_cut`, `cut_eq_one`, `cut_eq_zero`, `cut_antitone`, `ψp_add_plateau` | Codex native cancel-model port | cutoff continuity and `ψp + plateau = 1` |
| `NativeMiddleField.Parameters.β_le_one`, `ψ_nonneg` | Codex middle field | weight bounds |
| my `LevelTransition.index_zero_level` | `df7899d29` lane | `g(χ_p y) = g p + N²/2` |
| my `GoodWidthNumeric.bufferEta_pos_of_chart` | `6f69c38cb` | `η > 0` |
| canonical `C.rhoA_eq`, `C.rhoB_eq`, `C.gamma_eq`, `C.nu_eq`, `C.data.rhoA_pos`, `C.data.hkp`; `D.hrm`, `D.rm_pos` | fixed canonical sources | radii and levels |

- **Not redone.** FullGood (no new shrink of K), q work, the radial-defect derivative, middle finite exit.
- **Exact target.** Imported from the Codex `native_cancel_pangular_spec/objects`; not copied, edited or recompiled.

## Runtime

- Official Lean 4.35.0.
- Root `environment/build.py` (`6215411983…`) and `environment/environment.json` (`10fdb874818f…`), unchanged since setup
  `2103e9101`.
- No dependency rebuild. Self-watchdog: main 12–14 s, gate 11 s, peak RSS < 4.3 GB.

## Source and every attempt (all kept under `build/`)

| build | exit | what happened |
|---|---|---|
| `NativePAngularControl-001` | 0 | first build; one `introMerge` lint (two `intro`s) |
| `NativePAngularControl-002` | 0 | FINAL; intros merged; the log holds only `#print axioms` (std3). Source sha256 `0b19f717bfc8ff73509eb2a70f1d1bb33445107ae5420a4d053ec841f2dbfcf5` |
| `GateNPAC-001` | 0 | gate, first run; source sha256 `dfe75d59738cc04d2f6c5d9d0633dde2e8006e020ae9326f2fb7053d7a85bc9d` |

The oleans are not committed: `NativePAngularControl.olean` `591534830b80dafd…`, `GateNPAC.olean` `70586d360407e07c…`.

## Gate (`build/GateNPAC-001.log`)

- All-owned and module-indexed, including private and generated declarations. It throws on a non-std3 axiom, an owned
  axiom, and an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativePAngularControl 3`, `MODULE NativePAngularControlTarget 9`, `COUNT 12`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives std3 only. `#print` shows the full target and the literal `pReversalWeight`.
- An independent exact `example` re-proves the target, with the explicit `T2Space` binder.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

**Terminal.** `PAngularControl.nativePAngularControlTarget_holds [T2Space P]` proves EXACTLY
`PAngularControlTargets.nativePAngularControlTarget`.

**Statement.** For the raw data, the SAME `C`, any full constants `K` and the explicit `G : NativeGood C K …`, with
`k = GoodCancelConsts.parameters C K …`, there is `ρs` such that:
- `ρA ≤ ρs < ρB`;
- `ψp ρA ρB y ≥ 9/10` whenever `N(y) ≤ ρs`;
- the literal `pReversalWeight k y ≤ 1/10` for every `y` with `N(y) ≤ ρs`, or with `ρs ≤ N(y) ≤ ρB` and
  `τ²/4 ≤ axialDefect e₁ y`. Nothing is excluded: the origin, the axis, both closed faces and both orientations are
  all covered.

**Route.**
- **The cutoff radius `ρs`** (`exists_ρs_cut`). `ρA² = 2·lowerEps − η/2 < ρB² = 2·lowerEps + η/2`. The value 1 of `cut`
  at `ρA²` and its continuity give `ρs = √(ρA² + w′)`.
- **Inner branch.**
  - `N ≤ ρB < rm ≤ R` (since `ρB² < 3ε < 8ε < rm²`), so `index_zero_level` gives `g(χ_p y) = g p + N²/2`.
  - The literal middle plateau has `lo₁ = g p + γ − η/4` and `lo₂ = g p + γ + η/4`, with `γ = lowerEps`.
  - The raw gap `g p + ρB²/2 ≤ hi₁ = g q − ν − η/4` follows from `hlt` and `r₀² < 2ε`.
  - `ψp_add_plateau` gives `ψp + ψ = 1`, so `β·ψ ≤ ψ ≤ 1/10`.
- **Angular branch.** `G.hζmin` gives `‖ζ‖ ≥ 2δ`, so `β = cut(δ², (2δ)², ‖ζ‖²) = 0`.
- **Outside the actual oriented tube.** The weight is 0.

## Not claimed

p-entry, the radial-defect derivative or rate, finite exit, q-side dynamics, all-points escape, cancellation, a product,
DET or Freedman.
