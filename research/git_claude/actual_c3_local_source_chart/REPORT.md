# CL-ACTUAL-C3-LOCAL-SOURCE-CHART: report

The task contract is integration `7f4e72887`, `coord/lead/tasks/CL-ACTUAL-C3-LOCAL-SOURCE-CHART/TASK.md`. Commits so far: ACK `5d7e504ae`, freeze `654581fe0`.

## Result

`c3LocalSourceChartTarget_holds : c3LocalSourceChartTarget` is PROVED (`source/C3LocalChart.lean`). The frozen literal raw consumer gives `c3LocalSourceChart_exact`.

For every original `T`, every `hT` and every `w : Vertex T 2`, with `m = T.kinkCount 2 w` and `s = T.sign 1 v j`:
- **Chart.** `χ = c3LocalChart T w s : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁)`, where `t₁ = 1/4`. It is a genuine Mathlib open partial homeomorphism: source and target are open, and the forward and inverse maps are continuous. The compact `Sum` source of `5f3988c1a` is UNCHANGED, seam duplication included.
- **Source.** `χ.source = (0, 1/4) × (1/8, 1/4)` (`c3LocalChart_source`). It is nonempty and contains `(1/8, 7/36)`.
- **Hit.** `χ (1/8, 7/36) = Sum.inr ⟨(1/8, crossingSource m s), _⟩`, by root's `radialSource_at_crossing`.
- **Forward map.** On the source, `χ x = Sum.inr ⟨(⟨x.1,_⟩, radialSource m s x.2), _⟩`. This is the ORIGINAL `(t, r) ↦ (t, radialSource m s r)`; only the subtype proofs are existential.
- **Consumer.** `fVal (truncC3Map (χ x)) = thirdCoreTrack T w ⟨x.1,_⟩ (radialSource m s x.2)`, from `truncC3Map_inr` (`5f3988c1a`, rfl).

## Construction

1. **Time factor.** `timeIncl : (0, 1/4) → I` is an open embedding, because its `val` composite is the open-subset inclusion.
2. **Circle factor.** `radialIncl = radialSource m s` restricted to `(1/8, 1/4)`. It is the composite of:
   - `halfTime = radialLocalTime / 2`. This is literally an affine homeomorphism `addRight ∘ mulRight₀` of `ℝ`, with a nonzero slope by `left_lt_right`.
   - The open quotient map `ℝ → loopCircle`.
   - The homeomorphism `(circleCoordinate m).symm`.

   Injectivity: `halfTime` takes values in `[0, 1/2] ⊆ [0, 1)` (root `radialLocalTime_mem`), so `AddCircle.coe_eq_coe_iff_of_mem_Ico` applies. The factor is therefore continuous, injective and open, hence an open embedding.
3. **Track factor.** `trackIncl = (timeIncl, radialIncl)` into `{p : I × ThirdCircle // p.1 ≤ t₁}`. It is an open embedding, by the helper `isOpenEmbedding_of_val`: continuous, injective and open after `val`, with the product open map.
4. **Into the source.** `sourceIncl = Sum.inr ∘ trackIncl` is an open embedding into the whole compact `Sum`.
5. **Chart.** `χ = boxCoords.trans (sourceIncl.toOpenPartialHomeomorph)`, where `boxCoords` is the product of the two inverse open-subset inclusions.

## Receipts

All receipts: Lean 4.35, environment `08305ade…`, zero warnings, watchdog clear.

| module | receipt | exit | source sha256 | olean sha256 |
|---|---|---|---|---|
| C3LocalChartTarget (frozen) | build/C3LocalChartTarget-001.json | 0 | 4b334842b4b4… | 9e2fb4480a27… |
| C3LocalChart | build/C3LocalChart-001.json | 0 | c675ce3bc0d0… | b2b50a2f9c62… |
| GateC3LocalChart | build/GateC3LocalChart-001.json | 0 | 94c644962bd9… | 603d08e51b8b… |

- The frozen target bytes are unchanged since the freeze `654581fe0` (sha `4b334842…`).
- **Gate.** The gate is ALL56: 8 + 47 + 1 owned declarations, 22 of them generated; std3 `[propext, Classical.choice, Quot.sound]`; transitive closure 82106. Both producers are SUPPLIED with the exact frozen type.
- **USES.** `radialSource`, `radialLocalTime_mem`, `radialSource_at_crossing`, `circleCoordinate`, `left_lt_right`, `truncC3Map`, `truncC3Map_inr`, `openPartialHomeomorphSubtypeCoe`, `IsOpenEmbedding.toOpenPartialHomeomorph`, `AddCircle.coe_eq_coe_iff_of_mem_Ico`, `QuotientAddGroup.isOpenMap_coe`.

## Scope and limitations

- This is a TOPOLOGICAL local chart of the compact source. It makes no native differentiability claim, no transversality claim and no tangent-space claim; those belong to root `0c00acd6e` and are not duplicated here. It also does not claim a manifold structure on the whole `Sum`, Whitney loops, framing or DET.
- The chart covers the open box around the hit only. The seam (`t = 0`) and the cut (`t = t₁`) are outside its source.
- `radialSource`, `crossingSource`, `TruncatedC3Source` and `truncC3Map` are unchanged.
- The original theorem remains OPEN.

## Addendum: same-map interface extraction (integration `e38a03ae7`)

- **Freeze.** `f13a5793b`, `TruncC3CanonicalTarget-001`: exit 0, source `ed3f3b8a7318…`, olean `2673e8c0f631…`.
- **Proof.** `TruncC3CanonicalIncidence-001`: exit 0, source `52fa5a7d96ee…`, olean `b5f7fd13c564…`.
- **Gate.** `GateTruncC3Canonical-001`: exit 0, source `014612e9f2f0…`, olean `eed70ed96ec7…`.
  - ALL11 (6 + 4 + 1 owned, 4 of them generated); std3; closure 83242. All three receipts have zero warnings.
  - `truncC3MapSingleTorusIncidenceTarget` is SUPPLIED twice with the exact frozen type. `truncatedExtendedC3IncidenceTarget` is SUPPLIED by the cross-check.
  - LITERAL check: the target producer's value IS the constant `truncC3Map_single_torus_incidence`.
- **Direct theorem.** `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence T hT w` gives `OriginalSingleTorusIncidence (ieMarkedChart …) (crossingAngles s).1 (betaPt s) (truncC3Map T w) (Sum.inr ⟨(⟨1/8,_⟩, crossingSource m s), t₁_gt.le⟩)`.
  - The map is the LITERAL `truncC3Map T w`, the time is the literal `t₁ = 1/4`, and the source is the literal `crossingSource`.
  - The phases are `u = (crossingAngles s).1` and `β = betaPt s`, with `-(β : ℂ) = (crossingAngles s).2` by `neg_betaPt`.
- **Source of the proof.** It is the body of `truncatedExtendedC3IncidenceTarget_holds` (`5f3988c1a`), with the same suppliers. The existential `z₀` of root's `thirdCoreTrackTarget_holds` is identified with the literal `crossingSource` by root's `thirdCoreTrack_at_crossing` (`724f370fc`). No track geometry is reproved.
- **Cross-check.** `truncatedExtendedC3IncidenceTarget_of_canonical` re-derives the OLD existential target with the canonical witnesses `t₁`, `crossingSource`, `crossingAngles.1`, `betaPt` and `truncC3Map`.
- **Location.** The extraction is a new module in THIS scope. The old `actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean`, its target, its receipts and its olean `20c8b09e…` (pinned by this chart and by root) are NOT edited.
