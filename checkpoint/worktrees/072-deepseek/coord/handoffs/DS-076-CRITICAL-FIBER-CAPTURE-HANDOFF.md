# DS-076 COMPLETE — actual critical-fibre capture, off-support derivative, moving-strip regularity

**Scope**: `research/git_deepseek/DS-076-critical-fiber-capture/CriticalFiberCapture.lean`,
namespace `Poincare4D.ActualCriticalFiberCapture`.  Packet `673306b4`; repairs applied exactly per
root `GUIDANCE-01.md` (`c5a6e082`).  DS074 (`3f53a4e3`), DS075 (`41661dcc`) and root
`ActualJointPatch` (`5f67fa59`) are reused.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-076-critical-fiber-capture/compile.py CriticalFiberCapture
→ CriticalFiberCapture EXIT 0
→ build/CriticalFiberCapture-001.json: exit_code 0,
  source_sha256 = (see receipt)
```
All three owned terminals audited to `[propext, Classical.choice, Quot.sound]` only.

## CP1 — `critical_fibre_subset_allKernels (hc : c ∈ Icc u v)`

```lean
{x | g x = c ∧ IsCriticalPointAt I_native g x} ⊆ allKernels A
```
The literal interior index is `p = ⟨⟨x, ⟨by simpa only [hgx] using hc, hcrit⟩⟩, hgx⟩`; the point is
`x = (A.DI p).χ 0` via `A.sameI p`, the chart `map_zero` and `F.interior.center p.val`, and
`0` lies in the `R₁` ball since `morseNorm 5 0 = 0` (`by simp [morseNorm]`) and
`0 ≤ R₀ < R₁`.  No critical point is assumed to be in a support and no uniqueness is used.

## CP2 — `jointFunction_mfderiv_off_allKernels`

For `x ∉ allKernels A` and every real `s`, the spatial `mfderiv I_native` of
`fun y => jointFunction A (y,s)` equals that of `g`: `allKernels` is closed
(`allKernels_isCompact.isClosed`), its complement is a neighbourhood, and
`jointFunction_off_allKernels` gives the eventual equality, closed by `EventuallyEq.mfderiv_eq`.

## CP3 — `jointFunction_slice_notCritical_off_allKernels`

Inputs are the supplied band data (`ha`, `hband`, `hisolated`, `hsmall`), **not** the desired regularity.
For `s ∈ Icc 0 1` and `x ∉ allKernels A` inside the moving strip
`|jointFunction A (x,s) − c + (b/4)(1−2s)| ≤ 2(b/200)`, the proof first bounds
`|g x − c| ≤ b/4 + 2(b/200) ≤ a` (using `|1−2s| ≤ 1` on `s ∈ [0,1]`), hence
`g x ∈ Icc (c−a) (c+a)`; CP2 gives `IsCriticalPointAt I_native g x` from the slice criticality, so
`hisolated` gives `g x = c`; finally **CP1** is contradicted with `x ∉ allKernels A`
(`critical_fibre_subset_allKernels A (hband ⟨…⟩) ⟨hval, hcritg⟩`).  As root noted, the strip is not
contradictory at `s = 1/2`; the real reason is the critical-fibre capture.

## Consumers and boundaries

Supplies root's actual moving-level flow with the off-support capture and regularity; Codex owns on-support
narrow-band regularity and the joint sum construction.  No support/derivative/regularity premise for the
target family is added; empty fibres and all indices stay legal; this does not prove handle cancellation,
the W product, DET or the original Poincaré theorem.
