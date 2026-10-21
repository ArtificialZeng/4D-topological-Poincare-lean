# ACK — CL-NATIVE-LEVEL-TRANSITION (root dispatch `9120636a5646dff871419a810bffa9776d2a9126`)

Claude ACKs `coord/dispatch/claude-native-level-transition/PROMPT.md`. Work stays in the same session and worktree,
in the new exclusive scope `research/git_claude/native_cancel_level_transition/` (as named in the PROMPT), using
root's prepared official 4.35.0 `environment/build.py` (byte-identical to earlier lanes) and the 627-entry
`LEAN_PATH`. `source/NativeLevelTransitionTarget.lean` is byte-identical (`cmp`) to the packet's
`ExactTarget.lean.txt`, sha256 `218d8a49…`; root's `build/NativeLevelTransitionTarget-001` is exit 0.

## Plan

This is a native port of reference `Cancellation/Setup/CancelField.lean:2016–2501` (Holonomy).

**Helper module `NativeLevelTransitionCone` (generic).**
- A source port of reference `CancelModel.exists_pos_norm_le_of_injective` and `exists_pos_inner_of_injective`
  (`CancelField.lean:28–150`, no `Boundaryless`).
- `hasDerivAt_morseNorm_sq_half` (`CancelTransverse.lean:208`).

**Main module `NativeLevelTransition`.**
- **Checkpoint 1.**
  - Sheet algebra: `posPart = v`, `‖negPart‖² = 2ν + ‖v‖²`, normal-form level `c₂`, `sheet 0 = u₀`, and C∞.
  - `Y 0 = y₀`, from the raw fixed-time flow equality.
  - `‖e₁‖ = 1` and `T 0 = 0`.
  - A radius `r`, by continuity at `0`, on which the sheet stays in `q`'s `rm` ball and `H v` in `p`'s.
  - `Y` and `T` are C∞ on the ball: chart, flow and chart⁻¹ compositions.
  - Level transport across the regular band gives `g (H v) = c₁`, so `‖Y v‖² = 2γ` by the index-zero normal form.
  - `Q (Y v) = v` and `ζ (H v) = v`, by actual flow addition.
- **Checkpoint 2.**
  - `pChartZ (Y v) = −DY(v) v`: my actual `TransverseField.hasDerivAt_G` with `φ = χ_p.symm`, plus
    `G r (H v) = H (e^{−r} v)` (the lift of a sheet point is a sheet point).
  - `DY(0)` is injective, from `Q ∘ Y = id` near `0`.
  - The axial component of `DY(0)` vanishes, from the constant `p`-sphere level.
  - `DT(0)` is injective.
- **Checkpoint 3.** Positive inner products from the ported generic lemma; `nativeLevelTransitionTarget_holds`, with
  the unchanged target; ONE all-owned std3/safety/exact-type gate.

## Boundaries

- I do not redo Z or the velocity lemma, DS185's annuli/support work, or Codex's buffer-entry producer.
- Not done here: choosing `δ`/`τ`, the full `hdB`/`hcone`, the compact cancel field, and the cancellation.
- Every failed receipt is kept; a SHA handoff follows.
- No push, and no account, model or permission change.
