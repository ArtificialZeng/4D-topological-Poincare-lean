# CL-ACTUAL-FREE-FACE-TUBE-CORRECTION — report

- **Lane.** Claude proof engineer, contract `26c7fa755` (`coord/lead/tasks/CL-ACTUAL-FREE-FACE-TUBE-CORRECTION/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`. Only the exclusive new scope `research/git_claude/actual_free_face_tube_correction/` was written. Earlier scopes (`c249aeac3`, `9e85e98b4`, …) are imported only.
- **Result.**
  - L2c-ii is reduced, for the ACTUAL index-two point, to ONE exact geometric leaf. It is a level isotopy of the outgoing level carrying the actual free-face image onto a closed sub-tube of the SAME `D₂` dome face.
  - Every other part is PROVED from original data:
    - CP1, the actual normal coordinates and the closed embedding of the real free face;
    - CP2, the relative deep-fixed correction `J` with forward/inverse collar formulas, glued to the existing trace.
  - The unconditional raw L2c-ii (`fullTubeCorrectionTarget`) is retained and NOT claimed. It is proved EQUIVALENT to the leaf (`unconditional_iff_leaf`).

## Frozen target

`source/TubeCorrectionTarget.lean`, frozen at `c6fe32ba7` (`TARGET_FREEZE.sha256` `17c301cb…`, recorded in `4366fd77d`; Target001 exit 0).

**Inputs.**
- Original `A₀`, `F`, `RegularEndpoints`, `c ∈ allCriticalValues F`, the raw `AdjacentGap c c₃`.
- An interior `p` with `hk2 : F.interior.k p = 2`.
- `D₂ = indexTwoChart F p hk2`, i.e. `toIndexTwo (F.interior.D p) hk2 p.property`. It is literally the original chart, transported along `k(p) = 2` and `g p = c` (so `c' = c`).
- The dome level below `c₃`.

The old arbitrary-parameter `FreeFaceTubeCorrection` is used ONLY at this actual chart. It is never asserted for mismatched indices or unrelated charts.

**Outputs (all retained).**
- The crossing:
  - `ρ ≤ r(D₂)²`, `A`, the suspension `S`, `E = S.endpointHomeomorph`;
  - `e` with its value and deep laws (both directions), `E` deep-fixed;
  - `a = e ∘ cut` with its lower-deep and cell-copy laws;
  - L2c-i `CrossingFreeFaceLevel`.
- The band and trace:
  - the SAME band `B`, with `HasBandBeltFramedTransport` and `OpenFaceCollar`;
  - `ψ` with `CollarLaws`;
  - `H = ψ ∘ a`, with deep lower copies, the face laws in both directions, the literal dome face and the ends.
- **CP1.**
  - The SAME chart: `(A.DI p).χ = (indexTwoChart F p hk2).χ`.
  - The point formulas `P = χ ∘ freeFaceModel`, `e = E ∘ χ ∘ freeFaceModel` and `H = B.flow(ℓ − s) ∘ E ∘ χ ∘ freeFaceModel` on the whole cut free face.
  - The level law, and `IsClosedEmbedding` of the free face into `FullLevel s`, with range `freeFaceLevelImage`.
  - The exact inverse normal coordinates, and injectivity.
- **CP2 (`ConditionalCorrection`).** For EVERY `0 < κ < r(D₂)` and EVERY `IsLevelIsotopy K` with `K 1 '' freeFaceLevelImage = domeSubtube D₂ κ`, there is a `J` such that:
  - `CorrectionLaws` hold (below);
  - `J ∘ H` keeps the deep lower copies;
  - `J ∘ H` carries the whole cut free face EXACTLY onto `beltTubeMap D₂ '' {‖n‖ ≤ κ}`;
  - `FreeFaceTubeCorrection F c ρ A D₂ ε H p` holds.

`IsLevelIsotopy K` means: `K 0 = id`, `K` and `K⁻¹` are jointly continuous, and both physical ends are preserved at all times.

`CorrectionLaws` (with `L = c + b/4 − ε`, `λ(t) = projIcc((t − L)/(s − L))`) are:
- fixed on `g ≤ L`, both directions;
- `g ∘ J = g`;
- on the collar `L ≤ g ≤ s`, for the level point `z` on the SAME `B` flow line (`z = faceProjection B s y`):
  - `J y = flow (K λ z) (s − g y)`;
  - `J⁻¹ y = flow ((K λ)⁻¹ z) (s − g y)`;
- `J = K 1` on the level `s`, both directions;
- both ends preserved, both directions.

No correction, isotopy, matching certificate, collar equivalence or desired `J` is an input of the proved target.

## Proof (`source/TubeCorrection.lean`)

### CP1 — actual normal coordinates (the c249 chain, now POINTWISE)

1. **Cap stage, `comparisonCell_free_point`.**
   - On the free face, the original cut-cell point is `boxCapMap δ R h (x, 0)`.
   - The actual `capTransport` of the time-one positive-cone gauge sends it to `(recombine (√(2δ+r²) • x.1) (r • x.2), 0)`.
   - The cap coordinate `u = (√(2δ+R²))⁻¹ • √(2δ+R²) • x.1 = x.1`.
   - `gauge = 1` and `energy = R²`, so the factor is `alpha = r/R`.
   - The new cap radius is `√(2δ+r²)`.
2. **Rounding stage, `coneRound_free_point`.**
   - `‖neg‖² = (2ε+r²)‖x.1‖² ≤ 2ε + r²`, so the sharp bound is `max(r², ·) = r²`.
   - `√(smoothCap/r²) · r = √smoothCap`.
   - The image is `freeFaceModel`.
3. **Actual cut and native interior steps.**
   - `actualCut_free_point` goes through `boundedModelInitial_apply` and `boundedModelEndPair_cell`, with `δ = q.ε` by `heq`.
   - `pasting_free_face_point` goes through `controlledAllStrataPastingHomeomorph_on_region`, the interior region pair, `controlledInteriorLiteralPair_apply` and `nativeInteriorPoint = χ`.
   - Result: `P (cellMap q) = (A.DI p).χ (freeFaceModel A p q)`, with `freeFaceModel A p q ∈ interiorBall A p`.
4. **Trace formula.**
   - `e = E ∘ P` gives the `e` formula.
   - L2c-i puts `a (cellCopy q)` at `ℓ = c + b/4`, and `collarLift_ell` gives `ψ = flow(ℓ − s)` there.
   - Hence `H (cellCopy q) = B.flow (E (χ (freeFaceModel q))) (ℓ − s)`, at level `s`.
5. **Inverse coordinates.**
   - `smoothCap_pos`: for `t ≤ 2ε + r²` and `δ < r²`, `smoothCap > 0`. The transition is `0` below `r² + 2ε − δ`; above it, `smoothCap ≥ r² − δ`.
   - So `q.1 = (√(2ε+r²))⁻¹ • neg` and `q.2 = ‖pos‖⁻¹ • pos`.
6. **Closed embedding.**
   - Injectivity: the inverse flow `flow(·)(−t)`, then `E.injective`, `nativeInteriorPoint_injective`, and `freeFaceModel_injective`.
   - Continuity: `H ∘ adjunctionCell ∘ Sigma.mk`.
   - The free face is a closed subset of the compact cell, and the level is T2. So `Continuous.isClosedEmbedding` applies.

### CP2 — the relative collar correction (`collarCorrection`, `correctionLaws_holds`, `conditionalCorrection_holds`)

- **The map.** `collarMap Φ y = if g y ≤ L then y else collarStep Φ y`. Here `collarStep Φ y = flow (Φ (λ(g y)) (faceProjection B s y)) (s − g y)`, along the SAME `B.dynamics` flow.
- **Continuity.** By `continuous_if_le`. The collar branch is continuous on the closed collar (`continuousOn_iff_continuous_domRestrict`). Both branches agree at `g = L` because `λ(L) = 0` and `K 0 = id`.
- **Inverse.** It is `collarMap` with `(K t).symm` (`collarStep_inv`). The proof uses the value law, `add`, `zero`, and `faceProjection_flow_back`.
- **Image equality.** On the level `s`, `λ = 1` and `J = K 1`. So the hypothesis `K 1 '' freeFaceLevelImage = domeSubtube D₂ κ` turns into the literal image equality of `J ∘ H` on the cut free face.
- **Deep fixing.** Deep lower copies of `H` sit at `g ≤ c − b < L` and are fixed.

### `unconditional_iff_leaf`

Given the proved `ConditionalCorrection`, `UnconditionalCorrection ↔ ∃ κ ∈ (0, r(D₂)), LevelTubeIsotopy (freeFaceLevelImage A H p) (domeSubtube D₂ κ)`.

## The exact remaining leaf, and why it is a new geometric theorem

`LevelTubeIsotopy (freeFaceLevelImage A H p) (domeSubtube D₂ κ)` for the produced actual data. Both sets are now PROVED to be closed embedded copies of `D² × S²` in the 4-dimensional regular level `s`:
- the actual free face, by CP1;
- the dome tube, by its `beltTubeHomeomorph` collar.

They are NOT equal, and no model computation identifies them.
- **The free-face image** is `B.flow(ℓ − s) ∘ E ∘ χ` of an explicit model set. `E` is the endpoint of the time-dependent suspension flow of the rounded family.
- **The dome tube** is `χ` of the model belt tube directly at the level `s`.
- **Why they differ.** Nothing in the library ties `E` to `χ` or to `B`. As recorded in `MARKED_TRACE.md`, their vector fields, trajectories and normal coordinates are independent constructions.

Carrying one onto the other needs normal-tube uniqueness for the two belt-sphere markings, plus isotopy extension in the level, both relative to the ends. Neither is in Mathlib or in the project. This is a genuine theorem to prove, not a missing export.

Everything that turns such an isotopy into the actual L2c-ii correction, glued with the existing trace, is proved here (CP2).

## Exact remaining DAG

1. **OPEN, leaf L2c-ii★.** `LevelTubeIsotopy` above: tubular uniqueness plus isotopy extension in the regular level. Then `fullTubeCorrectionTarget` follows by `unconditional_iff_leaf`.
2. **OPEN, L4.** `CommonCrossing` two-critical compatibility.
3. **OPEN, L5.** Meridian reparametrization to the reference pair.
4. **INPUT.** Global singleton incidence (Whitney/DET).

## Receipts

| step | result |
|---|---|
| TubeCorrectionTarget-001 | exit 0, frozen `c6fe32ba7` |
| TubeCorrection-001 | exit 0, clean log; std3 |
| GateTC-001 | exit 0: TubeCorrection 44 + TubeCorrectionTarget 32 = COUNT 76, std3/safety; three expanded consumers, including the ORIGINAL-data consumer at the actual index-two point |

Scratch elaboration iterations ran outside the scope; none of them is a scope receipt.
- `generalize` was not type-correct, and was replaced by `set`.
- A kernel "invalid projection" from `.2` on an `∃` appeared in the gate draft, and was replaced by `obtain`.

## Not claimed

- The unconditional L2c-ii (the leaf above).
- `CommonCrossing` compatibility.
- The meridian reparametrization.
- Two-critical M3, cancellation, Whitney/DET.
- The original theorem.
