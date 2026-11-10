# slice_unclasp — slice-fixing local unclasping, its stage criterion, and the angular reparametrization

Author: Claude lead (LEAD-011), 2026-11-10. Namespace `Poincare4D.SliceUnclasp`. Lean 4.35.0, the scope's
`environment/environment.json` (own objects + the `ideal_step_one` environment). All statements below are sub-lemmas
for Freedman 1982, Lemma 8.1 (row I6a of the lead plan). **They are not Lemma 8.1 and not the Poincaré theorem; the
original theorem `poincare_4d_topological` is INCOMPLETE.**

## What is proved (officially compiled, kernel-checked)

| Frozen target (module, hash prefix) | Proof | Receipt | Audit |
|---|---|---|---|
| `sliceMoveTarget` (`SliceUnclaspTarget.lean` rev 2, `f3c83c03e404`) | `sliceMove_holds` | `build/SliceUnclasp-001.json` (exit 0, empty log) | `build/AuditSliceUnclasp-001.json`, `COUNT 95`, `SLICE_UNCLASP_EXACT_FROZEN_TYPES_OWNED_STD3_PASS` |
| `sliceStagesTarget` (same file) | `sliceStages_holds` | same | same |
| `angleShiftTarget` (`AngleShiftTarget.lean`, `755f53754b67`) | `angleShift_holds` | `build/AngleShift-001.json` (exit 0, empty log) | `build/AuditAngleShift-001.json`, `COUNT 67`, `ANGLE_SHIFT_EXACT_FROZEN_TYPE_OWNED_STD3_PASS` |

Axioms of all three proofs: `propext`, `Classical.choice`, `Quot.sound` (printed by the gates). The gates check: the
proof constants have exactly the frozen target types (`ci.type == mkConst target`), the targets live in the frozen
modules, every constant of the owned modules is free of axioms / `unsafe` / `partial` / `implementedBy` and depends
only on the three standard axioms, the consumed October declarations come from their true modules, and the named
"consumes" relations hold (following generated auxiliary declarations).

### Statements

* `slice : Set Ambient := {p | p.1 = locθ₀}` — the meridional slice of the model at the angle `locθ₀ = π - 1/4`.
* **`sliceMoveTarget`.** For every `s > 0` there is a homeomorphism `g` of the model with: `g p = p` on the slice;
  `g p = p` off `solidTorus 1`; `g (solidTorus 1) ⊆ solidTorus 1`; and `‖(g p).1 - locθ₀‖ ≤ s` for every point `p`
  of the child `localTube` (the standard level tube over the levels `[-1/32, 0]`).
* **`sliceStagesTarget`.** Nested stages `T k` of a metric space with finitely many pairwise disjoint charted copies
  of `solidTorus 1` in `T k`; every point of a charted torus lying in the fixed set `A` is charted from the slice;
  every component of `T (k+1)` lies in a charted `localTube`; the charted `slice ∩ solidTorus 1` are small at deep
  stages, uniformly in the chart. Then `ShrinksInside T A`.
* **`angleShiftTarget`.** `25/8 < π`, and for every real `α` with `25/64 < α < 2π - 25/64` a homeomorphism `g` of the
  model with `(g p).2 = p.2`, `(g p).1 = α ↔ p ∈ slice`, and `g '' localTube = localTube`.

### How

* Model move `angCIter (j+m) ∘ sliceTwist ∘ localLift`.
  `localLift` (October) fixes the slice (its bump vanishes for `|θ| ≥ 1/2`). `sliceTwist` is the October `localTwist`
  cut off away from the slice: on the real lift of the angle it is `lam c` (a composite of two ramps, shift by `c` on
  `[-1, 1/2]`, identity off `[-2, 2]`, explicit inverse); on the lifted child it equals `localTwist`
  (`sliceTwist_localLift`), so the October box fit `boxNorm_localTwist_localLift_le` applies. `angC` contracts the
  angle towards `locθ₀` and changes nothing else: it is the October `circleContraction` restricted to the invariant
  hyperplane `y₁ = 0`, the contraction factor (`1/2` on `solidTorus (7/8)`, `1` off `solidTorus 1`) passed through the
  fibre slot; iterating it sends the normalized angular distance `aN` to `0` (`exists_iterate_profile_le_half`,
  `iterate_profile_le_pow'`).
* Criterion: the October proof of `shrinksInside_rel_of_localLevelStages`, with `exists_transport'` on `solidTorus 1`
  and `exists_homeomorph_of_pairwise_disjoint_supports`; the fixed set is fixed because the move fixes the slice, and
  the diameter bound comes from "every moved child point is within angle `s` of a slice point" + uniform continuity of
  the finitely many charts of the chosen stage + the smallness hypothesis.
* Angle shift: off the clasp arc `‖θ‖ ≤ 25/64` the level tube is two straight strands
  (`mem_levelTube_iff_of_far`); the circle homeomorphism is a composite of two ramps in the coordinate
  `v = (θ - π).toReal`, the identity for `|v| ≥ π - 25/64`, with `shiftL α (-1/4) = α - π`.
  `25/8 < π` from `sin (π/32) < π/32` (the Mathlib `Pi.Bounds` module is not in the object bank).

## Review

`REVIEW-SLICE-20261110.md`: independent pre-proof review of revision 1 of `SliceUnclaspTarget.lean`
(`sliceMoveTarget` PASS, `sliceStagesTarget` PASS_WITH_SCOPE, no BLOCKER/MAJOR) with the lead's dispositions.
Revision 2 changed the header comment only (declarations byte-identical, checked mechanically); the revision 1 hashes
are in `TARGET_FREEZE.rev1.sha256`. `angleShiftTarget` was only read by the reviewer ("the right bridge and reads
true"); the proof modules were not reviewed by a second party (kernel + gates only).

## Provenance of the probes

`dev/probe-runs/` holds every scratch run (source snapshot and log): `002`, `003` (SliceUnclasp) and `008`, `009`
(AngleShift) failed and were corrected; `004`/`006` and `010` passed. Probes are not evidence; the evidence is the
official receipts in `build/`.

## Not claimed

Charts for any particular stages; that the ideal design satisfies the hypotheses of the criterion (this is module
`DiskShrink` of scope `ideal_lemma81`, not yet proved); Lemma 8.1; Steps 2 and 3 of §8; Theorem 8.1; standardness;
DET; the Poincaré theorem.
