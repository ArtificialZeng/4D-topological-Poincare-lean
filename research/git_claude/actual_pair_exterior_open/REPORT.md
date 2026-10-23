# REPORT — CL-ACTUAL-PAIR-EXTERIOR-OPEN

**Status: PROVED exactly as frozen.**
- Theorem `Poincare4D.ActualPairExteriorOpenProof.pairExteriorOpenTarget_holds : pairExteriorOpenTarget`.
- Frozen target: sha256 `397d9b2f…`, freeze `e83b3de77`.
- Proof commit `b5013ab0b`. Gate `GatePairExteriorOpen-001`: exit 0, std3 on 32 owned declarations.

## What is proved

The statement is root's FROZEN `originalBoxCP3Target` (`7a03ae053`, proved `59e40b830`), literally, with the SAME
`Φψ`, `G`, `ΨZ`, `J`, `Ψlow`, `Zlow`, plus two insertions.

1. **Retained** for the SAME produced lower block: `IsCompact Zlow`, physical-end avoidance,
   `∃ εL > 0` with the original level law, and LB-2's frontier witness `∃ O, IsOpen O ∧ (x ∈ O ∧ g x ≤ c₂ − δ₂ ↔ x ∈ Zlow
   over the open box)`.
   - The texts are verbatim from frozen LB-2.
   - In the proof they come from the SAME sibling LB-2 conjunct, by projection; nothing is re-produced.
2. **New**, inside the SAME `ΨZ` scope, after root's `placedCP3Conclusion`, under ONE explicit original-data input
   **`hsingle3 : ∀ i : Index F c₃, i = Sum.inl p₃`** (normalization; unproved; not added to the cp3 theorem):
   - `∀ y : C₂.lowerSet, jlower y ∈ Z ↔ y ∈ Zlow`, where `jlower y = (Φψ (lower₃ (C₂.lowerCopy y))).val`. That is,
     `range jlower ∩ Z = range jlow`, for ALL original lower points;
   - `∀ x : X, x ∈ Z ∨ x ∈ range jlower`, where `X = SublevelSpace g (c₃ + C₃.scales.b/4)`, the SAME codomain as `Φψ`;
   - **X1**: `IsOpen {x : X | ∃ hz : x ∈ Z, −1 < t (ΨZ x) ∧ ‖a‖ < 2 ∧ ‖c‖ < 2}`.

`hsingle2` and the lower window premise stay where they were. No global compactness of `X` is assumed, and neither
are openness, an extension or a cancellation.

## Proof (`spec/exterior_proof.lean.txt` → `source/PairExteriorOpen.lean`)

- **Inputs.** ONE call of my `pairBoxChartTarget_holds`. Inside the given-`Ψ` branch:
  - the sibling LB-1/LB-2 conjunct supplies the lower block with ALL its laws;
  - the universal BOX chart gives `ΨZ` for it;
  - root's generic `exists_placedCP3` gives `J` exactly as in root's own proof. It uses the SAME
    `cp3Target_holds` through `boxCP3Target_holds`.
- **Fibre lemmas.** The fibre lemmas are cut VERBATIM from the accepted BOX-CHART template: `hfib₂`, `hfib₃`, the slab
  forcing `hslab`, and `hY₃`. Here they are applied to ALL lower points.
- **(a) the exact intersection** follows from these fibre lemmas and `Ψlow`'s extension law.
- **(b) the cover**: `adjunction_inclusions_cover` twice, with `hsingle3` and `hsingle2`.
- **(c) X1**: `Φψ.isOpen_preimage`, then `isQuotientMap_adjunctionMk` for the moved adjunction `A₃`, then
  `isOpen_sum_iff`:
  - **cells at `c₃`**: `isOpen_sigma_iff`, and `hsingle3` leaves only the selected 3-cell. There the preimage is
    `(φ3 ∘ Ec₃ ∘ Dthree.se)⁻¹'(open box condition)`, by `ΨZ`'s third law;
  - **`C₂`'s adjunction**: the quotient criterion again, then
    - **cells at `c₂`**: `hsingle2`, then `φ2 ∘ Ec₂ ∘ Dtwo.se`, by `ΨZ`'s second law;
    - **ALL original lower points**: exactly `Subtype.val ⁻¹' O`, by (a), `ΨZ`'s first law and LB-2's frontier iff.

Why `hsingle3` is necessary: without it, any other `c₃`-cell whose moved attaching image meets the lower part of `Zo`
has, as its preimage, a nonempty set of face points. That set is not open, so X1 fails.

## Receipts (environment sha256 `6c3bd2da…`, recorded in `TARGET_FREEZE.json`; watchdog 8 GiB / 600 s)

| receipt | exit | peak | notes |
|---|---|---|---|
| `PairExteriorOpenTarget-001` | 0 | 4.60 GB | frozen |
| `PairExteriorOpenRaw-001` | 0 | 4.66 GB | frozen raw |
| `PairExteriorOpen-001` | 0 | 6.45 GB | the proof, 192 s |
| `PairExteriorOpenRetains-001` | 0 | 5.71 GB | the two projections |
| `GatePairExteriorOpen-001` | 0 | 5.06 GB | all-owned gate |

All five have zero warnings, and every `source_sha256` equals the committed source.

**Gate** (`GatePairExteriorOpen-001.log`):
- 32 owned declarations over 5 modules, std3, no owned axiom or unsafe/partial/implementedBy declaration;
- `@exactRaw pairExteriorOpenTarget_holds`;
- `retains_original_box_cp3` (onto root's frozen target) and `retains_pair_lower_block` (onto frozen LB-2);
- AVOIDS the five N5-discharging producers;
- ABSENT: root's `originalBoxCP3Target_holds` (not re-run), and the T1, whole3 and LB-1 theorems;
- USES `pairBoxChartTarget_holds`, `exists_placedCP3`, `boxCP3Target_holds`, `cp3Target_holds`,
  `isQuotientMap_adjunctionMk`, `adjunction_inclusions_cover`, the adjunction fibre lemmas, `isOpen_sum_iff`,
  `isOpen_sigma_iff` and `pairLowerBlockTarget_holds`;
- NO-RNBHD; closure 69731.

Pins: `SUPPLIER_PINS.json` covers 5 supplier objects, including root's `BoxCP3OriginalTarget`, `BoxCP3Transfer`,
`BoxCP3Main` and `BoxCP3Target`, read-only. Probes: `PROBE_PROVENANCE.md`, 5 runs.

## Remaining, NOT claimed

- **X2** (root): the compact-piece replacement by closed gluing in both directions. It consumes X1, `J`'s fixed laws
  and `IsCompact Z`.
- **X3**: the identification of the replaced space with `C₂.lowerSet` through `jlower`. The cover and the exact
  intersection exported here are its inputs.
- **X4**: ends and deep-part laws; the `collarDrop` law is still to be inspected.
- Cancellation, Whitney/DET, the product, the original theorem.

**Inputs still explicit**:
- `ψ` and its moved singleton, and the given `Ψ` (D);
- `hsingle2`, **`hsingle3`** and the lower gap (N).
