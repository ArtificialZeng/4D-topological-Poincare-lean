# CLAUDE handoff — CL-NATIVE-FULL-CANCEL-CONSTS (root dispatch `cfa8fceba4763edc756337f589a5c561fc0c84a6`; spec `0bce83784`)

**Proof commit `d7710c64a6eaa5feb0ea56398e128eb1892b4fe6`.** Scope `research/git_claude/native_full_cancel_consts/`; ACK `c6def120a`.
- **Sources.** `source/NativeFullCancelConsts.lean`, plus root's byte-identical `source/NativeFullCancelConstsTarget.lean`.
- **Receipt.** `build/RECEIPT-NFCC.md`, plus each build's `build/*.json` and `build/*.log`.
- **Gate.** `source/GateNFCC.lean`, run in `build/GateNFCC-001.log`: own 2, spec 32, COUNT 34, std3 only, with an
  independent exact-target `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_full_cancel_consts/objects` on `LEAN_PATH`, then `import
  NativeFullCancelConsts`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.FullCancelConsts.nativeFullCancelConstsTarget_holds [T2Space P]`.

**Type.** EXACTLY `NativeFullCancelConstsTargets.nativeFullCancelConstsTarget`, with its explicit `[_instT2 : T2Space P]`.
The output is `Nonempty (NativeFullCancelConsts B σ ε)`:
- `δ, δ', τ > 0`, with `2δ < δ'`, `δ'² < ε`, `τ² ≤ 1/4` and `4δ² < ε`;
- the actual whole oriented p-ball hdB at width `δ'`;
- the LITERAL strict normalized hcone.

## Route

All of this is assembled from actual suppliers, with no new geometric producer.
- **Raw levels.** From the raw `B` fields, `ρA² ≤ 2γ ≤ ρB²`, which gives `c₁ ∈ Ioo a b` and `B.lo < c₁`.
- **hdB.** `CancelHdB.native_cancel_hdB` (`2c67983b`) gives `δ₀`.
- **Width.** `δ' = min (δ₀/2) (√ε/2)`.
- **Cone.** `CancelNormalizedCone.exists_nativeCancelConeConsts` (root; source `69d48e53…`, olean `9b5cac6d…`) at `δ'`
  gives the cone constants.
- **Assembly.** The hdB field is the hdB restricted from `δ₀` to `δ'`; `qUq`/`negativeCoordinate` and
  `axis`/`transitionAxis` agree definitionally.

## Exact remaining inputs (not done here)

- **Canonical `B`.** It is produced from `nativeGoodPairAt` by GPT's `native_cancel_buffer_cone`. That producer also
  supplies the target's two raw level bounds `c₂ ∈ Ioo a b` and `c₂ < B.hi`, from its `c₂`/`η` formulas.
- **Neighbouring lanes.**
  - The full cancellation field and its nonzero theorem: root's `NativeMiddleField`, DS186 being repaired by Codex.
  - DS187: `qChartZ` transport.
  - The flow, then the 0/1 cancellation itself.
- Not claimed: Whitney/DET, 2-3 cancellation, a global product, Freedman/Poincaré. The original goal is NOT
  COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
