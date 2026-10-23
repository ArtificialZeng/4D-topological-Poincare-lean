# LB-1 — CL-ACTUAL-PAIR-LOWER-ATTACHING-CONFIGURATION: report

**Result.** The frozen `Poincare4D.ActualLowerAttachingConfigurationNext.lowerAttachingConfigurationTarget` (freeze
`a8267d87b`, sha256 `34cfe4d2…`) is PROVED, exactly as frozen, as
`Poincare4D.ActualLowerAttachingConfigurationProof.lowerAttachingConfigurationTarget_holds`.
- Proof commit `ac875fc56`. ACK `316b01a6b`, self-started per the user's instruction.
- Contract text: my assessment `930510eb0` §3 and erratum `29c640ea5`.

| module | receipt | exit | warnings | peak |
|---|---|---|---|---|
| `LowerAttachingConfigurationTarget` (frozen) | `-001` | 0 | 0 | 4.55 GB |
| `LowerAttachingConfigurationRaw` (frozen) | `-001` | 0 | 0 | 4.58 GB |
| `LowerAttachingConfiguration` | `-001` | 0 | 0 | 4.87 GB |
| `LowerAttachingConfigurationRetains` | `-001` | 0 | 0 | 4.83 GB |
| `GateLowerAttachingConfiguration` | `-001` | 0 | 0 | 4.91 GB |

**Gate.**
- std3 on all 26 declarations of the 5 owned modules.
- `@exactRaw` compiles against the real producer.
- `retains_moved_whole_three_handle` projects the target back onto whole3, so whole3 is extended, not weakened.
- The closure (59 023 constants):
  - USES the whole3 theorem as a black box, `adjunction_inclusions_cover` and the cut's `unionHomeomorph`;
  - AVOIDS every N5-discharging producer;
  - L0 and the T1 theorem are absent.

## What is proved

The whole3 target holds verbatim, plus ONE new conjunct inside the SAME `Dthree` existential, placed BEFORE the
given-isotopy branch. It holds for every admissible `ψ` and uses no `Ψ`.

The conjunct is conditional on ONE explicit premise on the ORIGINAL data: `∀ i : Index F c₂, i = Sum.inl p₂`. That
is, `p₂` is the only cell attached at `c₂`; it is a normalization output. Under it:
- **(i)** Take every incoming point `q` of the WHOLE original 3-cell whose model value `φ3 (Ec₃ (Dthree.sourceEquiv q))`
  lies in `slab Base`. Its moved face point is the `C₂` lower copy of a LITERAL point `y₃ q` of the ORIGINAL lower set
  `C₂.scales.cut.lowerSet ⊆ W`: `(H₂ (lowerCopy (y₃ q))).val = a₃ (m, w)` at its T1 face parameter.
- **(ii)** The literal 2-handle attaching region `C₂.attaching (face₂)` and `y₃` meet EXACTLY along the model
  incidence `φ2 (Ec₂ (Dtwo.sourceEquiv ·)) = φ3 (Ec₃ (Dthree.sourceEquiv ·))`.
- **(iii)** Their union is homeomorphic to `(H2 ∪ H3) ∩ slab Base`, by the SAME `Dtwo`/`Dthree` charts. The model
  ranges are exactly `H2 ∩ slab` and `H3 ∩ slab`.

This is the TOP DATA of the lower block: the actual attaching configuration of the pair in the lower set. It is NOT
the lower block itself.

## Proof

There is no replay. From whole3's EXPORTED `a₃`, `law3`, `hInc`, `Dtwo`, `Dthree` and `hsq3`:
- The moved point `H₂⁻¹ (a₃ (par q))` lies in the adjunction cover. If it lay on the only `c₂` cell `p₂`, T1's
  incidence would put its model value in `H2 ∩ slab`, so on `p₂`'s attaching face, where cell and lower copies agree
  (`adjunction_coherence`).
- The cut's own `unionHomeomorph` reads a lower copy back as its literal point (`unionHomeomorph_lower`). So `y₃` is
  continuous, and no compactness of the faces of OTHER `c₂` cells is needed.
- The fibre relation is T1's incidence again. The closed union is `exists_union_homeomorph` on the compact closed
  pieces `face₂` and `Λ'`. `y₃` is injective via the attaching square `hsq3` and `Q`.

## Why the isolation premise, and what is not claimed

`Index F c₂` contains EVERY critical point at value `c₂`, interior or end, and T1's incidence is only about `p₂`. So
without the premise, the moved sphere may run over another `c₂` cell, and (i) is false. The premise concerns the
original data only, never outputs. Cells at lower values lie inside `C₂`'s lower set and need nothing.

Not claimed:
- LB-2, the lower block: a compact `Zlow ⊆ C₂.lowerSet` with `Zlow ≃ₜ BOX` extending this chart;
- the `cp3` transfer, the given `Ψ`, the Whitney/DET producer of `ψ` and its moved singleton;
- cancellation, the product, the original theorem.
