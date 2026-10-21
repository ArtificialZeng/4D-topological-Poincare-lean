# CLAUDE handoff — CL-NATIVE-TRANSVERSE-FIELD (root dispatch `391ad82fc341df3e73878ce7e476ecc9dad3e39c`)

**Proof commit `dabc46d6fc01398fd659eb20076096d415ec119f`.** Scope `research/git_claude/native_transverse_field/`; ACK `2d24a41ef`.
- **Sources.** `source/NativeTransverseVelocity.lean` (generic helper) and `source/NativeTransverseField.lean` (main),
  plus root's byte-identical `source/NativeTransverseFieldTarget.lean`.
- **Receipt.** `build/RECEIPT-NTF.md`, plus each build's `build/*.json` and `build/*.log`. The failed receipts are
  kept.
- **Gate.** `source/GateNTF.lean`, run in `build/GateNTF-001.log`: own 41 + 8, spec 14, COUNT 63, std3 only, with
  an independent exact-target `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_transverse_field/objects` on `LEAN_PATH`, then `import
  NativeTransverseField`, which imports `NativeTransverseFieldTarget` and `NativeTransverseVelocity`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.TransverseField.nativeTransverseFieldTarget_holds`.

**Type.** LITERALLY `NativeTransverseFieldTargets.nativeTransverseFieldTarget`, with exactly its own instance
arguments. No `T2Space` is needed.

**All target clauses are proved,** with `c₂ = g q − ν` and the raw `hreg : g ⁻¹' Ioo lo hi ⊆ F.regularFlowDomain c₂`:
- the tube is open, and every tube point is a native interior point;
- `w` and `ζ` are C∞ on the tube;
- `Ω` is open, and `(0, x) ∈ Ω` with `G 0 x = x`;
- `G` is C∞ on `Ω`;
- the bundle section `⟨x, Z x⟩` is C∞ on the tube;
- on the tube, eventually in `r`: `G r x` is in the tube, `g` is preserved, and `ζ (G r x) = e^{−r} ζ x`;
- `dfV g Z = 0`, `dζ(Z) = −ζ`, `dζ(V) = 0`, and `Z = 0 ↔ ζ = 0`;
- `ζ` is invariant along the actual flow, within the tube.

## Key native lemmas (reusable)

- `TransverseVelocity.contMDiffAt_velocity_of_isInteriorPoint`. This is generic, for any
  `I : ModelWithCorners ℝ (Fin n → ℝ) H` with `[IsManifold I ∞ M]`. The velocity field of a smooth family `G` with
  `G (0, ·) = id` is a C∞ section at every INTERIOR point. It replaces the reference's `[I.Boundaryless]` lemma, and
  is needed because native `fiveModel` has boundary.
- `TransverseField.tube_interior` and `tube_five_interior`. These derive interiority from Codex's
  `morseNormalChart_ball_interior` and `F.flow_interior_iff`.
- `TransverseField.band_not_mem_closedSmallBall` and `smallBall_level_ne`. From the raw regular-domain input alone,
  band points avoid every closed small ball, and the level `c₂` misses the small balls (`F.π_flow`'s premise).
- `contMDiffOn_G`, `contMDiffOn_Z`, `eventually_G`, `df_Z`, `dζ_Z`, `dζ_V`, `Z_eq_zero_iff` and `ζ_flow`.

## Exact remaining inputs (not done here)

- **DS184.** The numeric buffers, closed-small-ball exclusion, regular domain and compact η₀ margin that instantiate
  `hreg`.
- **Cancellation field.** Cone/radius control and the full compact field (reference CancelField/CancelFlow), then
  the 0/1 cancellation itself.
- **Codex.** The q/p composition and full isolation.
- Not claimed: Whitney/DET, a global product, Freedman/Poincaré. The original goal is NOT COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
