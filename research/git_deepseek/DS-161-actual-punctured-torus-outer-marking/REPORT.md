# DS-161 actual punctured-torus outer-floor marking

DeepSeek mathematical author (`deepseek-flash/max`). Task
`DS-161-ACTUAL-PUNCTURED-TORUS-OUTER-MARKING` owns only this directory. This
packet is the one missing original marked-face input for `FullProductExists`,
parallel to the Codex `actual_punctured_torus_quarter_image` proof. It is not a
retry of the old DS-160 work and does not repeat the full floor image.

## Input consumed unchanged

* **Codex+DeepSeek compiled seed** `28e5b535a5c6255aa312912d5726d2bd9248b94e`:
  `research/git_codex/actual_punctured_torus_quadrant_seed`, source
  `source/ActualPuncturedTorusQuadrantSeed.lean`, sha256
  `bc8faf933e9443ef4eb6743f211fca4ecea838a50e93161d2232f301639ef5c0`.
  Its official primary `ActualPuncturedTorusQuadrantSeed-003` exited 0 with
  empty log
  `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`;
  its final `Audit-002` enumerates ALL 23 owned declarations under exactly
  `propext`, `Classical.choice`, `Quot.sound`.
* The module imports `ActualPuncturedTorusQuadrantSeed` and opens
  `Poincare4D.ActualPuncturedTorusQuadrant` plus
  `Poincare4D.ActualBoundaryPsi.TorusCore`. The literal `quarterLift` and
  actual quotient map `quarterMap : C(quarterLift, torSurf)` with
  `quarterMap_val w : (quarterMap w).val = π w.val` are used through
  `quarterMap_val` only. No homeomorphism or image property of `quarterMap` is
  assumed or reproved.
* The original floor objects are the supplied already-imported
  `floorPage`, `floorChart`, `ringChart`/`ringLift`, `pagePart`, `floorSurf`,
  `surfChart`, and `floorSurfHomeo : floorSurf c ≃ₜ torSurf` from
  `ActualBoundaryPsi.TorusCore`. No chart geometry is reconstructed and no new
  circle, model, or floor domain is introduced.

## Exact output

Namespace `Poincare4D.ActualPuncturedTorusOuterMarking`; module
`ActualPuncturedTorusOuterMarking`.

```
theorem floor_inv_inner_circle (s : Bool) (w : quarterLift)
    (hw : ‖w.val‖ = (1 / 40 : ℝ)) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ) = (thF', (5 * w.val)⁻¹)
```

This is the original marked-face identity: on the actual inner circle
`‖w‖ = 1/40`, the inverse actual floor chart lands on the original outer-floor
page point `(thF', (5 w)⁻¹)`.

The easy derived spatial norm is also proved:

```
theorem floor_inv_inner_circle_norm8 (s : Bool) (w : quarterLift)
    (hw : ‖w.val‖ = (1 / 40 : ℝ)) :
    ‖(((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ).2‖ = 8
```

So the actual inner circle is exactly the original outer floor circle
`‖q‖ = 8`, not an arbitrary new circle. No further goals were added.

## Proof shape

Let `q := (5 * w.val)⁻¹`. From `‖w.val‖ = 1/40 ≠ 0` get `w.val ≠ 0`, and
`‖q‖ = ‖5 * w.val‖⁻¹ = (5 * 1/40)⁻¹ = 8` by `norm_inv`, `norm_mul` and
numerals. Then `q ∈ floorPage` by `mem_floorPage_of_ring` with
`2 ≤ ‖q‖ = 8 ≤ 8`; the norm bounds `‖q - 1‖ ≥ 7` and `‖q + 1‖ ≥ 7` are the
provided `norm_sub_norm_le` proof of that lemma.

Set `x := (thF', q)`. Then `x ∈ pagePart = {thF'} ×ˢ floorPage` and hence
`x ∈ floorSurf (xor s true)`. Using `floorSurfHomeo_apply`,
`surfChart_page`, `floorChart_ring` and the definitions of `ringChart` and
`ringLift`, together with `(5 * (5 * w.val)⁻¹)⁻¹ = w.val`, gives

```
(floorSurfHomeo (xor s true)) ⟨x, hx⟩ = quarterMap w.
```

Applying the inverse homeomorphism through `Homeomorph.symm_apply_apply` and
taking the underlying subtype value yields the stated pair. Both sides use the
same internal `c = xor s true`; there is no quadrant/sign analysis, no band
geometry, and no change of model.

## Build and audit evidence

* Official Lean 4.35.0, `autoImplicit=false`, `maxHeartbeats=8000000`.
* Final primary math build `build/ActualPuncturedTorusOuterMarking-003.json`,
  run after the last math source modification: exit 0, empty log
  `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`,
  source sha256
  `9c84d6536b0dca98fe56f1ce26f2afaa8600e599b8a07ed9af9f0348debc0f09`
  both before and after (`source_sha256_after` equal), olean sha256
  `6ca49510187ad3b88bb44375c04ec1cc85369d21210cd042b5586655ad5c4768`.
* ONE final all-owned audit, `build/Audit-001.json`, run after that final math
  compile: exit 0, audit source sha256
  `e0cc941a0732eb1491d732c839ac95a71b3d8357b887085d5bde1680373ab1f7`,
  log sha256
  `3c5e0063a21bdee2423d3719fcdce47628f266ce8200a654a77581d7273288dd`,
  olean sha256
  `b95c80f8bc8e6bc2508b78f3b1ca4377e77418ca4fc037e78aa43a3be783705f`.
  The scan reports `MODULE ActualPuncturedTorusOuterMarking 2`, `COUNT 2`,
  `STD3 #[propext, Classical.choice, Quot.sound]`. Both owned declarations are
  non-private, non-internal, non-unsafe, non-partial, not `implementedBy`, not
  owned axioms, and depend exactly on the standard three axioms. The two
  `#print axioms` queries and the key `#print` of `floor_inv_inner_circle`
  confirm the required statement.
* Environment sha256
  `aed19ea83f53ada09036311af4d27e273a107f9a0b372b12adf96d922bc3b741`;
  helper `environment/build.py` sha256
  `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`.

Earlier primary `001`/`002` and all previous counters and WIP are retained as
history, not final binding evidence. No dependency was rebuilt.

## Scope

This packet asserts only the original outer-floor marking of the actual inner
circle, and the derived norm-8 coordinate. It does **not** assert
`FullProductExists`, `fullQuarterHomeo`, any `quarterMap` homeomorphism/image,
`psi`, Casson standardness, DET, or the Poincare theorem. It adds no
homeomorphism/image hypothesis, no new circle/model/floor domain, no sign
change, and no new geometric premise. Root owns Git and independent semantic
acceptance; the original Poincare theorem remains incomplete.

Status: AUTHOR_COMPILED. Root host Git handles the exact commit.
