# REPORT — CL-ACTUAL-PAIR-BOX-CHART

**Status: PROVED exactly as frozen.**
- Theorem `Poincare4D.ActualPairBoxChartProof.pairBoxChartTarget_holds : pairBoxChartTarget`.
- Frozen target: sha256 `dc04e6f3…`, freeze `945c6a5b3`.
- Proof commit `c6e27d7c6`. Gate `GatePairBoxChart-001`: exit 0, std3 on 87 owned declarations.

## What is proved

The frozen LB-2 target (`cbeb05a6a`), literally, plus ONE conjunct inside the GIVEN-`Ψ` branch, after `G`'s chart
laws. It holds for every admissible `ψ` with its moved singleton and EVERY given isotopy `Ψ` (support and continuity
premises as before). For the SAME `M`, `Mres`, `Φψ`, `G` and every lower block `(y₃, Gl, Zlow, Ψlow, hZlow)`
satisfying LB-2's OWN laws (cut verbatim):

- **Placement through the SAME realization**:
  - `jlow x = (Φψ (adjunctionLower (i := C₃.inclusion) att₃ψ (C₂.lowerCopy ⟨x, hZlow x.2⟩))).val`;
  - `j₂ q = (Φψ (adjunctionLower … (C₂.cellCopy ⟨.inl p₂, q⟩))).val` and
    `j₃ q = (Φψ (adjunctionCell … ⟨.inl p₃, q⟩)).val`, EXACTLY `G`'s two source maps (asserted by the generator);
  - `Z = range jlow ∪ range j₂ ∪ range j₃`.
- **Exact intersections**, on whole cells (every attaching and normal parameter):
  - `jlow x = j₂ q ↔ Ψlow x = φ2 (Ec₂ (Dtwo.se q))`;
  - `jlow x = j₃ q ↔ Ψlow x = φ3 (Ec₃ (Dthree.se q))`;
  - `j₂ q' = j₃ q ↔ φ2 (…q') = φ3 (…q)`.
- `IsCompact Z`, and `ΨZ : Z ≃ₜ BOX ∪ H2 ∪ H3` with `ΨZ (jlow x) = Ψlow x`, `ΨZ (j₂ q) = φ2 (Ec₂ (Dtwo.se q))`
  and `ΨZ (j₃ q) = φ3 (Ec₃ (Dthree.se q))`, with explicit membership proofs.

The literal `Zlow` of the original `W` is never united with the moved cells: it enters only through `jlow`.

## Quantifier placement (the one design decision)

LB-2's lower block lives in the LB-1/LB-2 conjunct, under isolation and the window premise. That conjunct is a SIBLING
of the Ψ branch, which owns `M`, `Mres`, `Φψ`, `G`, so no existential scope contains both.
- Re-producing either side inside the other would yield fresh, unrelated witnesses.
- So the chart sits in the Ψ branch, where `Φψ` and `G` are literally the SAME bound variables, and quantifies over
  EVERY lower block with LB-2's own laws.
- This needs no strengthening of retained outputs and no replay.
- It does not need isolation or the window premise. The hypotheses pin down everything used, so the statement is
  stronger without them.

Three Lean checks make it non-vacuous and SAME-witness:
- `boxChartInputs_holds` (freeze time, from LB-2): the hypothesis bundle is inhabited by LB-2's outputs on the SAME
  telescope.
- `boxChartSameWitness_holds` (`PairBoxChartConsumer`): under isolation, the window premise and the given `Ψ`, the lower
  block PRODUCED by the sibling LB-1/LB-2 conjunct gets the chart for the SAME `Φψ`/`G`.
- `retains_pair_lower_block` (`PairBoxChartRetains`): the projection back onto frozen LB-2, dropping only the new
  conjunct.

`y₃` and `Gl` are moreover unique given their laws, since `H₂ ∘ lowerCopy` is injective and `Gl` is fixed on both
pieces of its domain.

## Proof (`spec/box_proof.lean.txt` → `source/PairBoxChart.lean`)

ONE black-box call of `pairLowerBlockTarget_holds`, re-packed down to the Ψ branch.
- **Face parameter.** `par` and `hfacepar` are T1's face parameter for EVERY incoming point, read off the SAME
  `Dthree`. With the Ψ-branch moved-face law they give `H₂ (att₃ψ q) = a₃ (par q)`. A `subst` lemma over
  `incomingFace` elements avoids a dependent rewrite.
- **Original adjunction fibres.** `adjunctionCell_eq_lower_iff` and `adjunction_coherence`, for `C₂`'s adjunction and
  for the moved one.
- **Slab forcing.** If `C₂.lowerCopy z = att₃ψ q`, then `q`'s model point is in `slab`. Otherwise it lies in `H2`, so
  T1's whole-cell incidence `hInc` puts `a₃ (par q)` on the 2-cell. `H₂`-injectivity then makes `C₂.lowerCopy z` a
  cell copy, whose fibre lies on the attaching face, inside `slab` (`Dtwo.whole_incoming_model_iff`).
- **The pulled-down points.** `C₂.lowerCopy (y₃ q) = att₃ψ q`, by `H₂`-injectivity, from the `y₃` law and the
  moved-face law.
- **The three iffs** follow from these, from `Ψlow`'s extension law, from `Gl`'s laws, and from `BOX ∩ H2`,
  `BOX ∩ H3 ⊆ slab`.
- **`ΨZ`** comes from `exists_box_union_chart` (`PairBoxChartTools`), a thin wrapper of the proved
  `exists_union_homeomorph`, with fibre relation `jlow x = c ↔ Ψlow x = G c`. `IsCompact Z` follows from `ΨZ`.

No `Ψ` is inferred from `ψ`. No `ΨZ`, compatibility or regular-neighbourhood theorem is assumed; the gate's name guard
confirms the last.

## Receipts (environment `287cdfdf`; watchdog 8 GiB / 600 s)

| receipt | exit | peak | notes |
|---|---|---|---|
| `PairBoxChartTarget-001` | 0 | 4.60 GB | frozen |
| `PairBoxChartRaw-001` | 0 | 4.64 GB | frozen |
| `PairBoxChartInputs-001` | 0 | 5.16 GB | freeze-time input inhabitance |
| `PairBoxChartTools-001` | 0 | 4.13 GB | |
| `PairBoxChart-001` | 0 | 5.07 GB | the proof, 120 s |
| `PairBoxChartRetains-001` | 0 | 5.10 GB | projection onto frozen LB-2 |
| `PairBoxChartConsumer-001` | 0 | 5.46 GB | SAME-witness consumer |
| `GatePairBoxChart-001` | 0 | 5.01 GB | all-owned gate |

All receipts have zero warnings; every `source_sha256` equals the committed source.

**Gate** (`GatePairBoxChart-001.log`):
- 87 owned declarations over 8 modules, std3, no owned axiom or unsafe/partial/implementedBy declaration;
- `@exactRaw pairBoxChartTarget_holds`;
- AVOIDS the five N5-discharging producers;
- ABSENT: the T1, whole3 and LB-1 theorems;
- USES `pairLowerBlockTarget_holds`, `exists_box_union_chart`, `exists_union_homeomorph`, the adjunction fibre
  lemmas, `whole3RetainedTarget_holds` and strong N3;
- NO-RNBHD; closure 69618.

Pins: `SUPPLIER_PINS.json`. Probes: `PROBE_PROVENANCE.md`, with 10 runs plus one pre-scope query.

## Spec conflicts

None. `j₂` and `j₃` match `G`'s source maps (LB-2 Target lines 312–335) textually. The same-witness placement needed
no retained-output strengthening (see above).

## NOT claimed — explicit next task

1. Restrict the reference `cp3` (`ReferencePairModelTarget.lean:73–83`) to `BOX ∪ H2 ∪ H3`.
2. Conjugate it by `ΨZ`.
3. Extend it by the identity, using LB-2's frontier law (the open-box part of `Zlow` is open in the lower set, here
   transported through the SAME `Φψ ∘ lower₃ ∘ C₂.lowerCopy`) and `cp3`'s off-support and `t = −1` laws.

Then come the cancellation and the identification of the result. The chart does NOT imply a product structure on
`W`, and nothing here completes the original theorem.
