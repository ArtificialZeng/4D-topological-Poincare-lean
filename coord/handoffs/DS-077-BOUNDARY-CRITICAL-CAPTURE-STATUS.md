# DS-077 STATUS — ACK + scope + probe committed; NO checkpoint compiled (draft only)

**Status**: INCOMPLETE.  No checkpoint is claimed.  The session's context budget was exhausted while
resolving the boundary API names; the draft in this scope is a skeleton and contains `sorry` placeholders,
so it is NOT a proof and must not be consumed.  Per packet instruction ("preserving failed attempts"),
it is committed as a draft only.

## What exists

* `ACK.md` for packet `2524a604`.
* `environment.json` = root `actual_three_stratum_joint_patch` environment with the DS074, DS075 and DS076
  object banks prepended; `compile.py` copied from the root scope.
* `Probe.lean` (description only, not committed as a proof): confirmed
  * `bottom (U : Set P) : C(P, CappedCylinder (U : Set P))` and
    `top (U : Set P) : C(↥U, CappedCylinder (U : Set P))` (bundled continuous maps — CP2's pullback of the
    off-support neighbourhood is `Continuous`/`continuous_subtype_val` composition with these);
  * `BottomFamily.center : (F.bottom.D p).p = ↑p` and the analogous `InteriorFamily.center`;
  * `kernel A (.inr (.inl p)) = bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁`, with
    `bottomKernel U D e R = bottomHalf U (closedHandle D) e '' parameterKernel D e R` and
    `parameterKernel D e R = {q | morseNorm 4 (modelHandleMap hk (handleHeight D) (handleRadius D) q.1)^2
      + e*q.2 ≤ R²}` (from `OriginalEndKernels.lean`);
  * `MorseChart.map_zero` and the `modelHandleMap` names are **not** in scope under those bare names:
    the remaining resolution work is to open `…Morse.CellAttachment` / `…Morse.ManifoldCellAttachment` and
    find the actual zero lemmas (`χ 0 = p`, `modelHandleMap … 0 = 0`) and `bottomHalf`'s second-component
    zero (`F.bottom.zero p.val` gives `bottomHalf U (closedHandle (D p)) (e p) (q,0) = bottom U (closedHandle (D p) q)`).

## Exact next steps (in order)

1. resolve the zero lemmas for `χ`, `modelHandleMap`, and `bottomHalf/topHalf` at time `0`;
2. CP1: for `x` with `f₀ x = c` and critical, form `p : BottomAt c`; show
   `x = (F.bottom.D p.val).χ 0`; then `bottom U x = bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val) ((0 : StandardHandle …), 0)`
   using `F.bottom.zero`; and `(0,0) ∈ parameterKernel … (A.qB p).R₁` because `morseNorm 4 0 = 0` and
   `e*0 = 0 ≤ R₁²` (from `q.R₀_nonneg`, `q.R₀_R₁`, `R₁ > 0`), so `bottom U x ∈ kernel A (.inr (.inl p))`;
3. CP2: `jointFunction_mfderiv_off_allKernels` composed with the continuous end map, using
   `EventuallyEq.comp_tendsto`/`Continuous.tendsto` and `Filter.EventuallyEq.mfderiv_eq` on the E4 model;
4. CP3: mirror DS076's repaired proof (`ba70f91b`) with `hend` in the baseline step and CP1 as the final
   contradiction — never a strip contradiction at `s = 1/2`.

## Boundaries

Downstream is root's native-end restriction of the actual moving-level flow.  This package does not prove
global product, DET or the Poincaré theorem, and no account/model/permission change was made.
