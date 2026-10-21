# CLAUDE handoff — CL-NATIVE-PBALL-NONZERO (root dispatch `27acf6192655939a079b8d7f24de08bf0b8d48a5`; spec `3049fb2f6`)

**Proof commit `3d06fd3f05c019ba4a9956aba0c8b9421896524a`**, with build logs in `3ff098caabff802e710fff127954af404c3ded88`. Scope `research/git_claude/native_pball_nonzero/`; ACK
`de9141217`. Root's CP1 pointer `f560e2645` was followed.
- **Sources.** `source/NativePBallNonzero.lean`, plus root's byte-identical `source/NativePBallNonzeroTarget.lean`.
- **Receipt.** `build/RECEIPT-NPBN.md`, plus each build's `build/*.json` and `build/*.log`. The failed build
  `NativePBallNonzero-001` is kept.
- **Gate.** `source/GateNPBN.lean`, run in `build/GateNPBN-001.log`: own 19, spec 8, COUNT 27, std3 only, with an
  independent exact-target `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_pball_nonzero/objects` on `LEAN_PATH`, then `import
  NativePBallNonzero`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.PBallNonzero.nativePBallNonzeroTarget_holds [T2Space P]`.

**Type.** EXACTLY `NativePBallNonzeroTargets.nativePBallNonzeroTarget`, with its explicit `[_instT2 : T2Space P]`:
the literal `pChartCancellationModel C k y ≠ 0` for every actual `p`-coordinate with `morseNorm² < 3ε`, for every
canonical `C` and produced `k`.

## Route

There is no new premise: no axis-of-ζ-zero, level, positive-λ or nonzero certificate.
- **Band.** DS184's `nativeCancellationBuffers` runs on the SAME `D`/`F`/`g`/`ε`, and `C`'s equations tie it
  to `C.data`. `λ > 0` follows from `η < ν − r_q²/2`.
- **CP1.** These lemmas are reusable:
  - `pb_pi_of_zeta_zero`: `ζ = 0` on the oriented tube gives `π c₂ x = χ_q u₀`;
  - `pb_axis_of_pi`: `y = ‖y‖ • axis`, from the SAME `entry` and the index-zero flow ray;
  - `pb_level_le_of_pi`: `g x ≤ g q − ε`, from the two actual `q`-arms, backward confinement and `D.disjoint`.
- **CP2.**
  - `pb_chartZ_ne_zero`.
  - `pb_pi_of_axis_band`: the general actual axis lemma.
  - `k.hdB` through `pb_defect_eq`.
  - The support nesting `βm'ψm' = 0 → βmψm = 0`.
- **CP3.** The model cases, then `C.data.axis_mem_orientedConeDomain`.

## Exact remaining inputs (not done here)

- **Ambient field.** The ambient total field `S` and its actual `p`-pullback identity belong to root and Codex
  (`cebbcf0c6`). This local formula is their consumer.
- **Neighbouring lanes.** The `q`-ball and `qChartZ` transport belong to DS187. Compact support, the flow and the 0/1
  cancellation are separate.
- Not claimed: Whitney/DET, a global product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
