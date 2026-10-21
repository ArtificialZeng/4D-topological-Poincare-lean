# CLAUDE handoff — CL-NATIVE-CANCEL-OUTSIDE-NONZERO (packet `554bb359f2bff2422dafe1e5ee8f68f926762aa0`; spec `1aaf42f24`)

**Proof commit `d0a517047e3f7e669182104026381e0a9e5263ec`.** Scope `research/git_claude/native_cancel_outside_nonzero/`; ACK `c96cba92e`.
The task was started from the exact READY shared-state row, after the p-ball handoff `75838859f`.
- **Sources.** `source/NativeCancelOutside.lean`, plus root's byte-identical `source/NativeCancelOutsideTarget.lean`.
- **Receipt.** `build/RECEIPT-NCO.md`, plus every build's `.json`, `.log` and source copy. Failed builds 001 and 002
  are kept.
- **Gate.** `source/GateNCO.lean`, run in `build/GateNCO-001.log`: own 11, spec 13, COUNT 24, std3 only, with an
  independent exact-target `example`.
- **Environment.** Root's `build.py`, official 4.35.0. The `LEAN_PATH` gains one entry,
  `native_pball_nonzero/objects`, so the frozen p-ball helper is imported at `3d06fd3f0`.
- **To consume.** Put this scope's `objects` and `native_pball_nonzero/objects` on `LEAN_PATH`, then `import
  NativeCancelOutside`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.CancelOutside.nativeCancelOutsideTarget_holds [T2Space P]`.

**Type.** EXACTLY `NativeCancelOutsideTargets.nativeCancelOutsideTarget`: `k.field x ≠ 0` for the SAME canonical
`S`, for every `x` with `g x ∈ Icc a b` outside both actual chart images of `{‖y‖² < 3ε}`.

## Reusable new lemmas

- `outside_orbit`: `π c₂ x = χ_q u₀` implies `F.flow (g x − c₁) x = χ_p y₀`.
- `outside_p_capture`: below `g p + ρB²/2`, `x = χ_p(l • ρB • axis)` with `0 < l ≤ 1`.
- `outside_arm_to_u₀`: one actual arm at level `g q − ε` flows back onto `χ_q u₀`.
- `outside_q_capture`: above `g q − ε`, `x = χ_q z` with `‖z‖² ≤ 2ε`.

## Exact remaining inputs (not done here)

- **Ambient assembly.** The first consumer combines this result with the p-ball (my `3d06fd3f0`) and the q-ball
  (DS187), through the assembly's actual inverse-chart pullbacks, to get `S(x) ≠ 0` on the whole strip. That belongs
  to root and Codex.
- **Then** compact support, the cancellation flow and the 0/1 cancellation.
- Not claimed: Whitney/DET, a global product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
