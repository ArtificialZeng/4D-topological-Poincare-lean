# CLAUDE handoff — CL-NATIVE-LEVEL-TRANSITION (root dispatch `9120636a5646dff871419a810bffa9776d2a9126`)

**Proof commit `df7899d29933ee3a5bd75547a6b4481cd23870ef`.** Scope `research/git_claude/native_cancel_level_transition/`; ACK `7d0033581`.
- **Sources.** `source/NativeLevelTransitionCone.lean` (generic helper) and `source/NativeLevelTransition.lean`
  (main), plus root's byte-identical `source/NativeLevelTransitionTarget.lean`.
- **Receipt.** `build/RECEIPT-NLT.md`, plus each build's `build/*.json` and `build/*.log`. The failed receipt is
  kept.
- **Gate.** `source/GateNLT.lean`, run in `build/GateNLT-001.log`: own 46 + 11, spec 16, COUNT 73, std3 only, with
  an independent exact-target `example`.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_cancel_level_transition/objects` on `LEAN_PATH`, then `import
  NativeLevelTransition`, which imports `NativeLevelTransitionCone`, `NativeLevelTransitionTarget` and
  `NativeTransverseField`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.LevelTransition.nativeLevelTransitionTarget_holds`.

**Type.** LITERALLY `NativeLevelTransitionTargets.nativeLevelTransitionTarget`, with exactly its own instance
arguments.

**Explicit-form producer.** `LevelTransition.native_level_transition`. It has the same content, with `c₁`, `c₂` as
variables and the equations `c₁ = g p + γ`, `c₂ = g q − ν`.

**All target clauses are proved,** on the raw inputs only (`u₀`, `y₀`, the fixed-time flow equality, and the
regular band):
- `Y 0 = y₀`, `‖e₁‖ = 1` and `T 0 = 0`;
- for an `r > 0`, `Y` and `T` are C∞ on `ball 0 r`;
- for every `‖v‖ < r`:
  - the sheet stays in `q`'s `rm` ball, and `H v` lies in `p`'s `rm` image;
  - `‖Y v‖² = 2γ`;
  - `Q (Y v) = v` and `ζ (H v) = v`;
  - `pChartZ (Y v) = −DY(v) v`;
- `DY(0)` is injective, and `axial e₁ (DY(0) w) = 0`;
- `DT(0)` is injective;
- `δ₀ ∈ (0, r]` with `0 < ⟪T v, DT(v) v⟫` for `0 < ‖v‖ < δ₀`.

## Reusable pieces

- `LevelTransitionCone.exists_pos_inner_of_injective` and `exists_pos_norm_le_of_injective`. These are generic,
  ported from the reference `CancelModel`.
- `LevelTransitionCone.hasDerivAt_morseNorm_sq_half`.
- `LevelTransition`:
  - linear algebra: `axialL`, `perpL`, `perpL_apply`, `transitionAxial_eq_sum`;
  - sheet algebra: `posPart_sheet`, `negPart_sheet`, `normSq_negPart_sheet`, `nf_sheet`, `sheet_zero`,
    `contDiff_sheet`, `lev_sheet`;
  - flowed sheet: `g_H`, `π_H`, `ζ_H`, `H_mem_tube`, `G_H`, `contMDiffAt_H`, `index_zero_level`.

## Exact remaining inputs (not done here)

- **Buffer levels.** The specialization `ν = ε₂`, `γ = ε₁` with the real flow equality belongs to Codex
  `native_cancellation_buffer_entry`; the transit gives the `ν = γ = ε` shape.
- **DS185.** Annuli, closed conical support, and compact, norm and interiority bounds.
- **Cancellation.** The choice of `δ`/`τ`, the full `hdB` and `hcone` on the tube, `CancelConsts`, the compact
  cancellation field, and the 0/1 cancellation itself.
- Not claimed: Whitney/DET, 2-3 cancellation, a global product, Freedman/Poincaré. The original goal is NOT
  COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
