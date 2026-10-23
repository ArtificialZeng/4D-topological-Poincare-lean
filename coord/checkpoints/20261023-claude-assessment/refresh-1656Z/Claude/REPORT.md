# REPORT — CL-ACTUAL-REPLACEMENT-LOWER-IDENTIFICATION (X3)

**Status: PROVED exactly as frozen.**
- Theorem `Poincare4D.ActualReplacementLowerIdentificationProof.replacementLowerIdentificationTarget_holds`.
- Frozen target: sha256 `c19b255b…`, freeze `f79b47fba`.
- Proof commit `4bc896039`. Gate `GateReplacementLowerIdentification-001`: exit 0, std3 on 31 owned declarations.

## What is proved

It is my frozen X1 target (`e83b3de77` / `b5013ab0b`), literally: the full original telescope and witnesses,
`hsingle2`, the lower gap, and the explicit `hsingle3` branch. In that SAME branch, after X1, it adds:

```
∃ E : C₂.scales.cut.lowerSet ≃ₜ {x : X | x.val ∉ Z ∨ x.val ∈ Set.range jlow},
  ∀ y, (E y).val = Φψ (adjunctionLower (i := C₃.inclusion) att₃ψ (C₂.lowerCopy y))
```

Here `X = SublevelSpace g (c₃ + C₃.scales.b/4)`, and `Z` and `jlow` are written out EXACTLY as in X1. The marking holds
on EVERY original lower point, not just as an equality of ranges. No new premise. Neither `E`, an embedding, a product,
nor any compactness of `X` or of the lower set is assumed.

## Proof

- **ONE call** of `pairExteriorOpenTarget_holds`.
- **Closed face inclusions.** `{q | onFace q}` is closed in `C₂.cells` and in `C₃.cells`.
  - `isClosed_sigma_iff` reduces this to fibres.
  - `hsingle2`/`hsingle3` leave only the selected interior cell, where `onFace` is `‖x‖ = 1`.
- **Continuous attaching maps.** `C₂.attaching` is continuous (from `continuous_allCellMap`), and so is
  `att₃ψ = (H₂ ≫ Mres ≫ H₂⁻¹) ∘ L⁻¹ ∘ C₃.attaching`.
- **New generic tool** `isClosedEmbedding_adjunctionLower_of_closed` (`ReplacementLowerTools`). The lower map of an
  adjunction space is a closed embedding when `i` is a closed embedding and `φ` is continuous.
  - For closed `C`, the quotient preimage of `lower '' C` is `C` on the lower summand and `i '' (φ⁻¹' C)` on the cell
    summand. This uses `adjunctionCell_eq_lower_iff` and `adjunctionLower_injective`.
  - It needs neither compactness nor an injective `φ`; DG's `isClosedEmbedding_adjunctionLower` assumes both.
- **The placement.** `y ↦ Φψ (lower₃ (lower₂ y))` is a closed embedding (`Φψ` is a homeomorphism).
- **The range is `Y`.**
  - `⊆`: if `jlower y ∈ Z`, X1's exact intersection gives `y ∈ Zlow`, so the point is in `range jlow`.
  - `⊇`: X1's cover, and `jlow = jlower|Zlow`.
- **`E = toHomeomorph ≫ setCongr`**; the marking law holds by `rfl`.

## Receipts (all exit 0, zero warnings; `source_sha256` = committed source)

| receipt | peak |
|---|---|
| `ReplacementLowerIdentificationTarget-001` (frozen) | 4.62 GB |
| `ReplacementLowerIdentificationRaw-001` (frozen raw) | 4.65 GB |
| `ReplacementLowerTools-001` | 2.60 GB |
| `ReplacementLowerIdentification-001` (proof, 170 s) | 5.25 GB |
| `ReplacementLowerIdentificationRetains-001` (projection onto X1) | 5.30 GB |
| `GateReplacementLowerIdentification-001` | 5.10 GB |

**Gate**:
- 31 owned declarations over 6 modules, std3/safety;
- `@exactRaw`, and `retains_pair_exterior_open` (onto frozen X1);
- AVOIDS the five N5 producers;
- ABSENT: root's original cp3 theorem and the T1, whole3 and LB-1 theorems;
- USES the X1 theorem, the new tool, the quotient criterion and the fibre lemmas;
- NO-RNBHD; closure 69766.

Pins: `SUPPLIER_PINS.json`. Probes: `PROBE_PROVENANCE.md`, 7 runs.

## Remaining, NOT claimed

- **X4**: the physical ends and the deep part. It includes the `collarDrop` inspection, and showing that `E` (or root's
  `X ≃ Y`) fixes the ends and the deep sublevel.
- Composing root's X2 `X ≃ₜ Y` with `E⁻¹` gives `X ≃ₜ C₂.lowerSet`, still conditional on:
  - `ψ`/singleton/`Ψ` (D);
  - `hsingle2`, `hsingle3` and the lower gap (N).
- Not claimed: cancellation as a final theorem, DET, Whitney discs, normalization, the product, the original theorem.
