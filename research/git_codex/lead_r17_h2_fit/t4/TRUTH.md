# TRUTH — LEAD-R17-H2-FIT (continuation 2, scope `t4`)

Independent adversarial review of the R2 supplier (`H2NFitR2`), parametric layout
(`H2NLayoutOf`), A2 proof (`H2NA2R2`), and T3 ports (`H2NChartsR2`, `H2NSlabChartsR2`,
`H2NWallReadR2`) produced in the parent scope `lead_r17_h2_fit`.

## 1. Mechanical verification of the parent scope

- Probe `dev/probe/AuditParent.lean` (run `002-AuditParent`, exit 0) imported all six
  parent modules together in the `t4` environment and checked:
  - All 96 declarations across `H2NFitR2`, `H2NLayoutOf`, `H2NA2R2`, `H2NChartsR2`,
    `H2NSlabChartsR2`, `H2NWallReadR2`: no `sorry`, `admit`, `unsafe`, `partial`,
    `implemented_by`, `_unsafe_rec`, or non-standard axioms (only `propext`,
    `Classical.choice`, `Quot.sound`).
  - Exact `isDefEq` type check of `Poincare4D.H2N.a2_on_jointR2` against the frozen
    `A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X)`.
  - Exact `isDefEq` type check of `Poincare4D.H2N.designedFitR2_zero_no_extra`.
  - All six parent `build/*-001.json` receipts have `exit_code: 0` and their
    `source_sha256` / `source_sha256_after` match `shasum -a 256` of the current
    files in `../source/`.

## 2. Adversarial review of `designedFitR2` for T4 (all indices, all four roles)

Question: does `sharpFittedPatchesR2_at` omit any certificate that T4(a)–(c) needs
from the opaque choice `designedFitR2 O i`?

| Role | Index | Base structure | What certifies it | Needed by T4? | Verdict |
|---|---|---|---|---|---|
| `yAway` | `i = 0` | Single `CoordinateFootprint (P ⊕ U)` (`bottomResident`) on `endBases U (lowerSide w 0)` | Supplier certificate `designedFitR2_zero_no_extra : bottomExtra = none` + fields `bottom_eq`, `yAway_side`, `yAway_resident`, `lower_clear` | Smooth ball depth on wall & both rims, smooth collar & slab product bands | **SURVIVES** |
| `yAway` | `i > 0` | Disjoint union of two `CoordinateFootprint`s (`bottomResident`, `E`) on `endBases U (lowerSide w i)` | Fields alone (`fit_positive_away_clearance`, proved for arbitrary `D`) + `yAway_side` | Disjoint compact ball-cylinder components; smooth wall/rim charts, collars & bands on each | **SURVIVES** |
| `yToward`, `qAway`, `qToward` | every `i ≥ 0` | Single `CoordinateFootprint (P ⊕ U)` (`upperY`, `upperQAway`, `upperQToward`) on `endBases U (upperSide w i)`, pairwise disjoint | Fields `yt_eq`, `qa_eq`, `qt_eq`, `*_side`, `*_interior`, `*_disjoint_*`, `upper_contained`, `fit` | Single ball-cylinder component per role; smooth wall/rim charts, collars & bands | **SURVIVES** |
| All roles | every `i ≥ 0` | Squeeze scale `b`, slab depth `shortDepth O i = 2 * squeezeScale O i`, disjointness from `freeBand O i` | Supplier certificate `designedFitR2_b : (designedFitR2 O i).b = (designedFit O i).b` + `b_pos`, `b_le`, `fit` | Exact compatibility with `smoothTrack`, `rawMotionAt`, `slabHeight`, `short_yToward_in_QOf` | **SURVIVES** |

Edge cases checked:
- Top-end footprints (`Sum.inr u` for `u : U`): `baseOf_side` forces every base point
  into `endBases U .top = range Sum.inr`, and `backedByCap U` is open in `W U`, so
  the local base-ball depth `markFootprintDepth B` pulls back smoothly across a
  neighborhood in `W U` (both indoors `0 < a < 2` and on the physical top boundary
  `a = 0` via `top` / `topStrip`). No additional supplier certificate is needed.
- Physical rim (`a = 0`) vs inward cap rim (`a = shortDepth O i`): `shortDepth_pos`
  and `mark_slab_depth_lt_two` hold from `b_pos` and `b_le` alone (`0 < shortDepth < 2`),
  so the physical rim lies on `cylinderBoundary U` with single additional cut `0 ≤ f`
  transverse to `cylinderBoundary U`, while the inward cap rim lies strictly indoors
  (`∉ cylinderBoundary U`) with two transverse cuts `0 ≤ f` and `0 ≤ 1 - slabHeight`.
- Old layout recovery: `jointLayoutOf_designedFit`, `jointSlabsOf_designedFit`,
  `jointPushOf_designedFit` hold by `rfl`.
- Non-vacuity at index 0: `away_zero_frontier` and `joint_slab_wall_residentR2_zero_away`
  inhabit the index-0 `yAway` wall unconditionally on R2.

## Verdict

**SURVIVES.** No certificate is missing from `designedFitR2`; no R3 supplier revision
is needed. `a2_on_jointR2` has the exact required frozen type on `jointLayoutR2` /
`jointSlabsR2` / `jointPushR2`. Proceeding directly to T4 on the R2 layout.
