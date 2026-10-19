# DS-077 COMPLETE — actual end-critical capture and OFF-support boundary regularity

**Scope**: `research/git_deepseek/DS-077-boundary-critical-capture/BoundaryCriticalCapture.lean`,
namespace `Poincare4D.ActualBoundaryCriticalCapture`.  Packet `2524a604`; root `ActualJointPatch`
(`5f67fa59`), DS074/075/076 and Codex on-support regularity (`fa28cc10`) reused, not redone.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-077-boundary-critical-capture/compile.py BoundaryCriticalCapture
→ BoundaryCriticalCapture EXIT 0
→ build/BoundaryCriticalCapture-00N.json: exit_code 0, source_sha256 = 03b500b5… / final receipt
```
All six owned terminals audited to `[propext, Classical.choice, Quot.sound]` only.

## CP1 — end-critical capture (bottom + top)

```lean
bottom_critical_mem_allKernels (A) (hc : c ∈ Icc u v) (x : P)
  (hx : f₀ x = c) (hcrit : IsCriticalPointAt E4model f₀ x) : bottom (U : Set P) x ∈ allKernels A
top_critical_mem_allKernels ... : top (U : Set P) x ∈ allKernels A
```
Proof: the literal end index `p` (subtype form, defeq to `BottomAt/TopAt`); the closed-cell zero
parameter `z := (⟨0, by simp [zero_le_one]⟩, ⟨0, by simp [zero_le_one]⟩)` with
`modelHandleMap … z = 0` (reduced to `recombine … 0 0 = 0`, closed by `funext i; simp [recombine]` — the
round-2 blocker); `closedHandle D z = D.χ 0 = D.p = x` via `MorseChart.map_zero` and `F.bottom/top.center`;
membership `(z, 0) ∈ parameterKernel D (F.…e p.val) (A.qB/T p).R₁` from `morseNorm 4 0 = 0`,
`e*0 = 0` and `positivity`; and `F.bottom/top.zero` at time `0` converts the half-map value to the end map.

## CP2 — off-support boundary derivatives

```lean
jointFunction_bottom_mfderiv_off_allKernels (A) (x : P) (hx : bottom U x ∉ allKernels A) (s : ℝ) :
  mfderiv E4model 𝓘(ℝ,ℝ) (fun y => jointFunction A (bottom U y, s)) x
    = mfderiv E4model 𝓘(ℝ,ℝ) (fun y => g (bottom U y)) x
```
(and the `top` mirror) by pulling the spatial off-support neighbourhood back through the continuous end
maps and applying `EventuallyEq.mfderiv_eq` on the ORIGINAL `E4` model; no derivative equality is assumed.

## CP3 — off-support moving-strip boundary noncriticality

```lean
bottom_slice_notCritical_off_allKernels (A) (ha : 0 < a) (hband : Icc (c-a) (c+a) ⊆ Icc u v)
  (hend : ∀ x, g (bottom U x) = f₀ x) (hisolated) (hsmall)
  (s) (hs : s ∈ Icc 0 1) (x) (hx : bottom U x ∉ allKernels A) (hstrip : |…| ≤ 2*(A.b/200)) :
  ¬ IsCriticalPointAt E4model (fun y => jointFunction A (bottom U y, s)) x
```
(and the `top` mirror with `hend : ∀ x, g (top U x) = f₁ x`.)  The proof bounds `|f₀ x − c| ≤ a` from the
strip (`|1−2s| ≤ 1`), transfers criticality through CP2 and `hend`, applies `hisolated`, and finishes by
**CP1 contradicting `x ∉ allKernels A`** — never by a false strip contradiction at `s = 1/2`.

## Boundaries

Supplies root's native-end restriction of the actual moving-level flow.  Does not prove global product,
DET or the Poincaré theorem; no account/model/permission change.
