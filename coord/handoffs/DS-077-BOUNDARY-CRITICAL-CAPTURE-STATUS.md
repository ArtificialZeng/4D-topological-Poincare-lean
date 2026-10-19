# DS-077 STATUS (attempt 2) — Lean invoked, CP1 blocked on the StandardHandle zero element

**No checkpoint compiled.**  This round actually ran Lean on the CP1 draft (bottom) twice; the concrete
blocker is the absence of a `Zero`/`OfNat 0` instance for `StandardHandle`, so the required "original zero
handle parameter" cannot yet be written as `(0 : StandardHandle k (4-k))`.

## Verbatim Lean error (official 4.35, root+DS074/075/076 object banks)

```
BoundaryCriticalCapture.lean:40:45: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  OfNat (StandardHandle (F.bottom.k ↑p) (4 - F.bottom.k ↑p)) 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  StandardHandle (F.bottom.k ↑p) (4 - F.bottom.k ↑p)
```
(and the same at the three other occurrences: the `parameterKernel` membership, the `closedHandle` zero
rewrite and the `bottomHalf` time-0 application).

## What is already correct in the draft

* `MorseChart.map_zero : ↑self.χ 0 = self.p` (probed, exact name);
* `BottomFamily.zero p q : bottomHalf U (closedHandle (D p)) (e p) (q, 0) = bottom ↑U (closedHandle (D p) q)`
  (probed, exact name and argument shape);
* `parameterKernel D e R = {q | morseNorm n (modelHandleMap hk (handleHeight D) (handleRadius D) q.1)^2
    + e*q.2 ≤ R²}` (probed);
* `closedHandle D q` reduces to `D.χ (modelHandleMap hk (handleHeight D) (handleRadius D) q)`;
* the literal bottom index is expressible without naming `BottomAt`:
  `{p : {x : P // f₀ x ∈ Icc u v ∧ IsCriticalPointAt E4model f₀ x} // f₀ p.val = c}` (defeq form used in
  the draft).

## Exact next fix (single remaining name)

`StandardHandle : ℕ → ℕ → Type` is defined in the ported `ManifoldHandle.lean` (around l.1599 uses,
ChartedSpace `standardHandleChartedSpace k (n-k)`), i.e. it is the pair of closed cells from
`closedCellClamp`.  Construct the zero parameter explicitly from that structure (a `⟨0, by simp⟩`-style
pair, or an existing `closedCellClamp`-zero lemma) and then
`modelHandleMap hk (handleHeight D) (handleRadius D) (that zero) = 0` (proved by `simp [modelHandleMap]`
in the draft once the element exists), so `(zero, 0) ∈ parameterKernel … R₁` follows from
`morseNorm 4 0 = 0`, `e*0 = 0` and `R₁² ≥ 0`.

After that the CP1 bottom/top proofs are the two rewrites already drafted, and CP2/CP3 mirror DS076
(`ba70f91b`) with the explicit `hend` baseline and the CP1 contradiction.

## Boundaries

No checkpoint is claimed; no account/model/permission change; root/Codex sources untouched.
