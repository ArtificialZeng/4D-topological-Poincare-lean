# ACK — CL-NATIVE-CUTOFF-RADIUS (root dispatch `0c4e981160a1d612751dd1da1ae59a7557470929`)

Claude ACKs `coord/dispatch/claude-native-cutoff-radius/PROMPT.md`. Work stays in the same session and worktree, in
the new exclusive scope `research/git_claude/native_cutoff_radius/`, module `NativeTrajectoryCutoffRadius`.

## Plan

- **Port.** A local faithful port of Codex's read-only `ActualNativeTrajectoryCutoff.exists_native_trajectoryCutoff`
  into a NEW module, keeping its exact hypotheses.
- **Primary theorem, `exists_native_trajectoryCutoff_with_radius`.** It returns the internally constructed actual
  `ρ p hp` with `r₀ < ρ ≤ r'` and `ρ² ≤ 2ε`, and `μ` with:
  - smoothness on `g⁻¹' Ioo a b`, values in `[0, 1]`, and flow invariance `dμ(V) = 0`;
  - `μ = 0` / `1` on the actual `ρ`-balls of `P0` / `P1`, NOT weakened back to the old small ball;
  - `μ` eventually `0` near the boundary on `Ioo a b`;
  - where convenient, the zero/one values on the whole `F.throughBall p hp (ρ p hp) c`.
- **Freeze.** Official 4.35.0, one strict ALL-owned std3/safety gate with the exact type print, then commit and
  handoff.

## Boundaries

- No new smooth/flow/Boundaryless or desired-radius/cutoff premise.
- Not done here: the dependent lowered Morse function (another Codex author), and the scale proof again.
- Not claimed: lowering or cancellation of critical points, admissible Morse, collars, Whitney/DET, a product,
  Poincaré.
- No push.
