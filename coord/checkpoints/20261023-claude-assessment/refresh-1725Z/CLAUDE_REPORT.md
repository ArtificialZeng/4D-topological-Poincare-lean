# REPORT — CL-ACTUAL-RELATIVE-CANCELLATION-ASSEMBLY

**Status: PROVED exactly as frozen.**
- Theorem `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds`.
- Frozen target: sha256 `308c00ad…`, freeze `d4f192524`.
- Proof commit `afb918990`. Gate `GateRelativeCancellationAssembly-001`: exit 0, std3 on 30 owned declarations.

## What is proved

It is root's ENTIRE original X4a target (`deb3a8a4…`), literally: every witness, plus `ψ` with its moved singleton,
the GIVEN `Ψ`, `hsingle2`, `hsingle3` and the lower gap. In its SAME `hsingle3` branch it adds:

```
∃ C : X ≃ₜ C₂.scales.cut.lowerSet,                       -- X = SublevelSpace g (c₃ + C₃.scales.b/4)
  (∀ x, ((C x).val ∈ range bottom ↔ x.val ∈ range bottom) ∧ ((C x).val ∈ range top ↔ x.val ∈ range top)) ∧
  (∃ d, d ≤ c₂ − C₂.δ ∧ d ≤ c₃ + C₃.b/4 ∧ (∀ x, g x ≤ d → (C x).val = x.val) ∧ (∀ y, g y ≤ d → (C.symm y).val = y.val)) ∧
  (∀ x, x.val ∉ Z → Φψ (lower₃ (C₂.lowerCopy (C x))) = x)
```

- The ends are kept as SETS, each end separately. Points on the unequal boundary cuts are NOT claimed fixed pointwise.
- `d` is one real threshold, common to both directions.
- No new premise.

## Construction, on ONE X4a call

- **`K`.** Root's `pairRelativeTarget_holds` is called once. In the `hsingle3` branch its `relativeReplacementConclusion`
  supplies root's SAME `K : X ≃ₜ Y`. `K` fixes the union of the ends in both directions and fixes points below `d₀` in
  both directions.
- **`E : C₂.lowerSet ≃ₜ Y`** is rebuilt from THIS call's witnesses. The construction is cut verbatim from my X3 template:
  closed faces (by `hsingle2`/`hsingle3`), continuous attaching maps, my
  `isClosedEmbedding_adjunctionLower_of_closed`, and X1's exact intersection and cover. No equality of witnesses from
  different calls is assumed.
- **`C = K ≫ E⁻¹`.**
- **Each end separately.** The membership chain for the placement `jx y`, using `hΦ2` and `r10`:
  - `C₃.homeo (C₃.lowerCopy ·)`: `C₃.ends` with `unionHomeomorph_trace` and `unionHomeomorph_lower`;
  - `L`: `r6` with `B₃.dynamics.ends`;
  - `H₂ ∘ Θ⁻¹ = M⁻¹ ∘ H₂`: `hM3`, and `M⁻¹` keeps each end because `M` fixes the union (`hM2`);
  - `H₂`: `r7`;
  - `C₂.homeo (C₂.lowerCopy ·)`: `C₂.ends` with the trace.
  `K` keeps each end as a set; this follows from its union fixing in both directions.
- **Deep part.** For `g y ≤ min (c₂ − b₂) (s − ε₃) (c₃ − b₃)`:
  - `H₂ (C₂.lowerCopy y) = y` (`r8`);
  - `M⁻¹ y = y` (`hM5` places `M`'s carrier above `s − ε₃`), so `Θ⁻¹` fixes `C₂.lowerCopy y`;
  - `r6` at `⟨y, _⟩` with the existing `collarDrop_of_le` and `B₃.zero` gives `H₂ (L⁻¹ y) = y`, hence `L (C₂.lowerCopy y) = y`;
  - `C₃.deep`.
  So `jx y = y`. With `d = min d₀ (…) (c₂ − δ₂) (c₃ + b₃/4)`, `K`'s deep law gives both directions of `C`.
- **Off `Z`**: `K` is the identity there, so `jx (C x) = x`.

## Receipts (all exit 0, zero warnings; `source_sha256` = committed source)

| receipt | peak |
|---|---|
| `RelativeCancellationAssemblyTarget-001` / `-Raw-001` (frozen) | 4.60 / 4.66 GB |
| `RelativeCancellationAssembly-001` (proof, 173 s) | 5.32 GB |
| `RelativeCancellationAssemblyRetains-001` (projection onto root's frozen X4a) | 5.31 GB |
| `GateRelativeCancellationAssembly-001` | 5.18 GB |

**Gate**:
- 30 owned declarations, std3/safety;
- `@exactRaw`, and `retains_pair_relative`;
- AVOIDS the five N5 producers;
- ABSENT: root's original cp3 theorem and the T1, whole3 and LB-1 theorems;
- USES `pairRelativeTarget_holds`, my X3 tool, `collarDrop_of_le`, `unionHomeomorph_trace`/`_lower`,
  `CommonCrossing.ends`/`deep` and `IsEmbedding.toHomeomorph`;
- NO-RNBHD; closure 69848.

**Root X4a evidence actually used.**
- Development used author checkpoint `b01b7a5e3`.
- Root has since SEALED it at proof `a6c267caa` / handoff `10842f9d0`; `AuditPairRelative-001` reports ALL63,
  std3/safety and an exact raw PASS.
- The four X4a sources are byte-identical between `b01b7a5e3` and `a6c267caa`.
- The oleans my builds imported equal root's final receipts: Main-002 `26b18fc3`, Target-001 `9b306695`, Tools-002
  `4631fd30`, Def-001 `d5b4bd8a`. They are pinned in `SUPPLIER_PINS.json`.

## Erratum to my X3 REPORT (scope sealed, so recorded here)

X3 `REPORT.md` §"Remaining" says "showing that E (or root's X ≃ Y) fixes the ends and the deep sublevel". The ends part
must be read as **exact membership of each end**, as proved here, NOT as pointwise fixing of all end points between the
unequal cuts.

## NOT claimed

Still explicit inputs:
- `ψ` with its moved singleton, and the given `Ψ` (Whitney/DET);
- `hsingle2`, `hsingle3` and the lower gap (normalization).

This is a finite conditional relative cancellation for one pair. It is NOT the Whitney/DET producer, arbitrary
simultaneous-cell cancellation, infinite Casson standardness, proper countable cancellation, the SAME-W product, or the
original theorem.
