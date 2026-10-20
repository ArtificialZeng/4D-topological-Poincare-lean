# Normal-preserving scalar map lifted to the native interval model

AUTHOR_COMPILED / FROZEN. Official Lean 4.35.0 mathematics and the first all-owned standard3/safety audit passed. This is author verification, not independent acceptance. No Git/index/Engine, other-scope source edits or reference rebuilds.

## Exact producer

Namespace `Poincare4D.NormalPreservingNativeLift`:
```
planeModel := 𝓘(ℝ,ℝ×ℝ)
nativeModel := (𝓘(ℝ,ℝ)).prod (𝓡∂ 1)

normalPreservingNativeLift
  (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
  (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) :
  PartialDiffeomorph nativeModel nativeModel
    (ℝ×unitInterval) (ℝ×unitInterval) ∞
```

With `scaledCoords w (t,s) := (t,w*(s:ℝ))`, the compiled source/target equalities are EXACT preimages of `P.source` / `P.target`. The compiled global formulas are
```
Q (t,s)      = ((P      (t,w*(s:ℝ))).1,s)
Q.symm(t,s)  = ((P.symm (t,w*(s:ℝ))).1,s).
```
The native interval component is the original subtype value s, unchanged, in both directions. There is no identification of I with ℝ, no clamp, no given Q or desired inverse-normal certificate. The positive physical scale hypothesis is retained as requested; inverse first-coordinate recovery uses the genuine scalar inverse identities rather than a false interval/real equivalence.

## Actual proof

`inverse_normal_on_target P hP z hz` derives `(P.symm z).2=z.2`: `P.map_target hz` places the inverse point in the actual source, `hP` applies there, and `P.right_inv hz` supplies the equality. `scaled_forward` / `scaled_inverse` then identify the scaled native points with the actual scalar forward/inverse images. Thus source/target mapping and BOTH inverse laws follow from the actual P identities.

`scaledCoords_smooth` uses the true Mathlib native Icc inclusion `contMDiff_subtypeVal_Icc`; it is jointly C∞ from `nativeModel` to `planeModel`. Composing P's genuine `contMDiffOn_toFun` / `contMDiffOn_invFun` on the exact preimages and projecting through the smooth continuous-linear first projection gives the real first coordinate. Pairing with the unchanged, genuinely native I-valued projection proves joint C∞ in both directions. Openness is the true continuous preimage of P's open source/target. Smoothness is claimed only on these actual domains.

The first mathematical build failed only on proof-only section-parameter inclusion, partial `Prod.ext` elaboration, and choosing the correct normed-plane smooth projection API. Those local issues were repaired; no mathematical premise or output was weakened.

## Evidence

- `build/NormalPreservingNativeLift-002.json`: actual compiler exit0, empty raw log.
- `build/Audit-001.json`: actual exit0, ALL24/std3/safety, run once after mathematical success.

ALL24 includes private/internal/generated declarations, not 24 independent mathematical theorems. Every owned declaration is automatically enumerated; transitive axiom sets are contained in `{propext, Classical.choice, Quot.sound}`; owned axioms, unsafe/partial declarations and `implementedBy` are rejected. The constructor prints exactly the standard three axioms. No `sorry` or new axiom is used. Source-before/source-after, environment, raw-log and object hashes were verified against CURRENT files; raw receipts retain actual UTC process times. The failed first receipt is retained.

Direct import prerequisite native126 is commit `515ff7ab43dccfd6d541541050f75feb2a9fb2dd`. `direct-source-bindings.json` pins its selected source/object against the successful Actual003 receipt and records the directly used Mathlib Icc/local-diffeomorphism API. Inherited objects were reused without rebuilding old references. Root's scalar producer `a8b7cf74aec0c160dea99d488751b5c02dc2742e` and actual continuous-foot producer `a2585546b0775e61412d962c8b347303bc271b16` are intended actual-consumer context, not imported premises or claims that their final SAME-W composition is already proved here.

## Exact remaining consumer

This closes the actual two-dimensional native scalar lift, including its true smooth inverse. Root still owns the product with the Fin3 identity, actual coordinate permutation, original physical-end/base chart and SAME original-W composition with the produced scalar calibration. This scope does not re-prove a scalar window, continuous foot record or whole-W foot calibration. Full relative (5,4) handle carrier/trace/attaching faces, exchange, physical-end component injection, Whitney/DET/cancellation/product and original theorem remain open.

Use `host-files.txt` for the isolated checkpoint; local objects and `.gitignore` are excluded. Independent acceptance remains separate.
