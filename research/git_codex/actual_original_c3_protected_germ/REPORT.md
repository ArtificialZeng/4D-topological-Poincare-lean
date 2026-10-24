# Open protected germ in the original complex source

Author proof complete for contract `2759254b7`; target frozen at `15aa2740c`. Import `ProtectedGermMain`, namespace `Poincare4D.ActualOriginalC3ProtectedGerm`.

`originalC3ProtectedGermTarget_holds : originalC3ProtectedGermTarget` proves the full contract. For every original `T`, `NoTerminalVertices T`, `w : Vertex T 2`, and **any** `F : ℂ → ieSet T (T.children 1 w).1` agreeing pointwise with `truncC3Map` through `originalDiskGluing`, it produces an open `V : Set ℂ` containing the literal original hit `z0`. Every point of V has norm strictly less than `(1+t₁) * outerRadius`, and at every point of V, F is `ContMDiffAt IPlane JFour ∞` and its actual `mfderiv` is injective. Both original signs are included. No continuity, smoothness or rank assumption on F is added. `originalC3ProtectedGerm_raw` repeats the exact frozen proposition literally.

Direct use, under the original native instances:

```lean
obtain ⟨V, hVo, hz0, hVdisk, hregular⟩ :=
  originalC3ProtectedGermTarget_holds T hT w F hF
```

Here `hF` is only the original literal gluing equality. This applies to root's global foldback witness without replacing its map, source, image or retained incidence.

## Actual proof and consumed geometry

The existing `originalDiskNativeTarget_holds` produces the original descended map f and the genuine source partial homeomorphism ψ, with ψ's exact `originalSourceCollar` formula on its open source, the actual retained point and the original native track germ. Surjectivity from the original `diskGluing_quotient` proves F and this f agree at **every** point of the original expanded disk. No new quotient construction is made.

Claude's actual `sourceSmoothInverseTarget_holds` supplies a genuine local smooth inverse e of that same `originalSourceCollar`, centered at `(1/8,7/36)`. The source neighborhood is intersected with ψ's source, the original native formula germ, and the actual marked-chart source. These are neighborhoods of the same parameter point, so a single open parameter set W is chosen. Then `V = e '' W` is open in the original ℂ source, contains the original z0, and the literal identities give

```lean
F z = c (markedTrack negative (e.symm z))
```

on all of V. The original `originalSourceCollar_norm`, together with `0 < t < 1/4` supplied by ψ, gives the strict expanded-disk interior bound throughout V.

`markedTrack_smooth` supplies actual global smoothness of the parameter formula. Its existing `markedTrack_derivative` factors through `normalColumns` and the actual `trackDerivative`. The existing `angular_normal_kernel` proves the normal columns injective. The existing `trackRadii_rank` proves the second factor injective for **every** parameter with `t > -1`, not merely the retained point. Thus no new sign algebra or rank-openness wrapper is needed. Smoothness of e and e.symm plus the local right-inverse identity show the derivative of e.symm is injective. Finally `chart_derivative_injective` gives the chart factor's injectivity. The chain rule therefore proves actual rank on every point of V.

The common open neighborhood is constructed from the explicit smooth formula and genuine smooth inverse. Infinity differentiability at a single point is not promoted to a neighborhood. The final transfer to F uses its pointwise equality on the open V, giving an eventual equality at every z in V.

Mathematical provenance: the original third-core retained native germ and collar geometry implement the original immersed-core preparation used in Freedman 1982, pp. 385/388. This proof consumes their exact formal producers; it makes no new historical or literature claim. It does not reconstruct a global source atlas.

## Validation

Official pinned Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No dependency library was rebuilt.

| Module | Final receipt | Result |
|---|---|---|
| ProtectedGermTarget | 002 | exit 0, zero warnings |
| ProtectedGermCalculus | 003 | exit 0, zero warnings |
| ProtectedGermCore | 002 | exit 0, zero warnings |
| ProtectedGermMain | 001 | exit 0, zero warnings |
| AuditProtectedGerm | 001 | exit 0, zero warnings |

The gate audits all 11 owned declarations, including 3 generated declarations and 0 private declarations. Only `propext`, `Classical.choice`, `Quot.sound` occur. No owned axioms, unsafe declarations, partial declarations or `implemented_by` annotations occur. The transitive producer/raw closure has 83,703 constants and zero unsafe constants; 5 core-library `implemented_by` annotations are recorded separately. The gate checks the exact frozen producer type, raw consumer and actual use of the original gluing/native/smooth-inverse/rank suppliers.

`environment/verify.py` checks final source/snapshot/before-after equality, immutable receipt/log/object/config/wrapper hashes, exact frozen target and literal raw body, official pins, and a bounded list of 7 direct supplier source/commit/object hashes. `VERIFICATION.json` stores the successful result. This is author verification, not independent semantic review or human acceptance.

All failed or superseded attempts remain preserved. Target001 had only an unused `hT` binder warning; Target002 renames that binder `_hT` and preserves the full proposition. Calculus001 needed an explicit `ContDiffAt` point; Calculus002 used a nonexistent convenience field and was corrected to `c.contMDiffOn.contMDiffAt`. Core001 needed explicit function-composition simplification and replacing `letI` by `let` for style. The final sources contain no admissions. There were no watchdog kills; maximum observed RSS was about 4.465 GiB under the 5 GiB limit. The builder uses 8,000,000 heartbeats, with Core lowered to 1,600,000.

## Scope retained

This is the genuine retained open germ in the original complex source. It does not prove global original C3 immersion, time-zero or terminal-boundary smoothing, the original bad-stratum cover, Whitney/dual/DET, or the full topological Poincaré theorem. The parent owns the global foldback and subsequent relative immersion consumer.
