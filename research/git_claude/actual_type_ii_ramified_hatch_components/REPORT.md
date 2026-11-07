# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_ramified_hatch_components/`.

| step | commit |
|---|---|
| Dispatch | `integration 9df36aadf` |
| Freeze | `6a4aa5180` |
| Review request | `c155f1d11` |
| Root raw approval, Core authorized | `262a7cb02` |

## Result

All three frozen contracts and all three full literals are proved with official Lean 4.35. The axioms are only
`propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof | module |
|---|---|---|
| `originalRamifiedPhaseTarget` | `ramifiedPhase_holds` | TypeIIRamifiedPhase |
| `originalRamifiedHatchComponentTarget` | `ramifiedComponent_holds` | TypeIIRamifiedComponents |
| `originalRamifiedChildParameterTarget` | `ramifiedChild_holds` | TypeIIRamifiedChild |
| the three full literals | `…FullLiteral_holds` | TypeIIRamifiedHatchLiteral |

**(1) The full actual phase, for every `n`.** Write `d_ℓ = 1 + (7 / (32 (k − ℓ))) v`.
- **Factor bounds** for `ℓ ≠ k` and `‖v‖ ≤ 2`: `‖4 (k − ℓ) + (7/8) v‖ ≥ 9/4` and `Re d_ℓ ≥ 9/16`.
- **The product.** The ORIGINAL `childPhase sign k v` equals `∏_{ℓ ≠ k} (‖d_ℓ‖⁻¹ • d_ℓ) ^ phaseExponent (sign ℓ)`.
- **The lift.** `φ_k = Σ_{ℓ ≠ k} e_ℓ arctan (Im d_ℓ / Re d_ℓ)` is continuous on `B₂`, `φ_k 0 = 0`, and
  `angleH φ_k = childPhase`.
- **The budget.** For `‖v‖ ≤ 17/64`: `|φ_k v| ≤ Budget_k = Σ_{ℓ ≠ k} 238 / (2048 |k − ℓ| − 119)`. Each denominator is
  positive and each summand is at most `238/1929`. If `n ≤ 9` then `Budget_k ≤ 8 · 238/1929 < 1`.

**(2) Two complete components.** Assume `Budget_k < 1`, or `T.kinkCount (D + 1) w ≤ 9`. Then:
- `descPiece T D w L 0 (h, v₀) = range G_false ∪ range G_true`, where
  `G_b ξ = q_h (U_h⁻¹ (A_k + c_n • C_m (±lq + wtr ξ)))`;
- both images are nonempty, compact and connected, and they are disjoint;
- both maps are closed embeddings of `B₂`;
- the connected components of the piece are the two images.

**(3) The unique native child parameter.** For each `b` and `ξ`, write `v = C_m W_b`, `z = U_h⁻¹ (A_k + c_n v)` and
`α = α_h − φ_k (v)` (the VARIABLE angle). Then:
- `‖z‖ ≤ 2`, `‖c‖ ≤ 2`, and `q_h z` lies in the SAME piece;
- the meridian equation `tubeChart (σ_b, ζ_b) = (α, C_m v)`;
- the SAME `hatchParam z = stdPattern sign k (−σ_b, c)`, with `c = C_s (e(σ_b)⁻² ζ_b)`, and this child parameter is
  unique.

## Proof

1. **Phase** (`TypeIIRamifiedPhase`).
   - **Product.** `phase_unclamped` reads `childPhase` as `innerPhaseExtension` at `u = 4 v`. Each other-port factor
     is the private `unitMap`, literally `‖D‖⁻¹ • D`, with `D = innerBase k u − blockCenter ℓ = 4 (k − ℓ) d_ℓ`.
     `unit_eq` writes this as `(r/|r|) · (‖d‖⁻¹ • d)`, and `even_zpow` removes `(r/|r|)^{±2} = 1`.
   - **Lift.** `exp_arctan_ratio` uses `Complex.tan_arg`, `Complex.abs_arg_lt_pi_div_two_iff`, `Real.arctan_tan` and
     `Complex.norm_mul_exp_arg_mul_I`. Then `Complex.exp_sum` and `exp_int_mul` give `angleH φ_k = childPhase`.
   - **Budget.** `|arctan t| ≤ |t|` follows from `Real.lt_tan`. The bounds `|Im d| ≤ λ b` and `Re d ≥ 1 − λ b`
     reduce `2 λ b / (1 − λ b)` exactly to `238 / (2048 |k − ℓ| − 119)`. The count of `ℓ ≠ k` is `n − 1 ≤ 8`.
2. **Components** (`TypeIIRamifiedComponents`). The generic lemma `components_generic` is stated for abstract data
   `(A, c, Φ, φ, K)` satisfying the actual guard, and is instantiated with the SAME `successor_holds` / `guard_iff`.
   - **Phase bound.** A guard point satisfies `‖v‖ ≤ 17/64` (`norm_tubeChart_le_seventeen_sixtyfourths`), so
     `|φ_k| < 1`.
   - **Angle range.** Then `α` lies in `slice_generic`'s range and above `WI`'s threshold (`alpha_range`, using
     `3 < π` inlined from `sin_lt` at `π/6`).
   - **The arcs.** `arc_at` is `tubeChart_arcI` / `III` with `ΘI σI = ΘIII σIII = α`, `WI_of_ge`, and `WIII = −WI`.
     It gives `(α, ±lq + wtr · frameMap … ζ)`.
   - **Solving.** `source_of_W` solves for the source point, and `point_generic` reconstructs the guard by `frameInv`.
   - **Disjointness.** `‖2 lq‖ = 1/2 > 4 wtr`.
   - **Components.** The piece is a disjoint closed union of connected sets, so
     `isPreconnected_iff_subset_of_disjoint_closed` applies.
3. **Child** (`TypeIIRamifiedChild`).
   - `point_generic` gives `z`, the meridian equation, and guard pair = `tubeChart (σ_b, ζ_b)`.
   - The SAME `inverse_holds` of the hatch meridian, with `left_inv` (`x = (σ_b, ζ_b)`), gives the preimage and its
     uniqueness.
   - `toPair_injective` turns this into the exact `hatchParam` equality.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt, under environment sha256
`9090c37a…`. This scope's Mathlib overlay has certificate `1a17cfdf…` and is not committed. Every log is empty, except
the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIRamifiedHatchTarget (frozen) | `-001` | `d70ec232…` | 3.81 GB | 5 s |
| TypeIIRamifiedHatchFullLiteralTarget (frozen) | `-001` | `be307e14…` | 3.81 GB | 5 s |
| TypeIIRamifiedPhase | `-001` | `23fc4dca…` | 3.89 GB | 8 s |
| TypeIIRamifiedComponents | `-001` | `aeaf1861…` | 3.87 GB | 6 s |
| TypeIIRamifiedChild | `-001` | `0ed894d9…` | 3.80 GB | 5 s |
| TypeIIRamifiedHatchLiteral | `-001` | `309c70ff…` | 3.66 GB | 5 s |
| AuditTypeIIRamifiedHatch | `-001` | `8ea23c0d…` | 4.58 GB | 157 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256` and root's `262a7cb02` record. MANIFEST lists every committed file.

**Development probe.** All 14 probe runs are archived; they are not evidence. The failures were:
- 004 and 005: `re` / `im` of a real-cast product; `norm_num` rewriting a norm; a missing `Circle.coe_prod` (replaced
  by `map_prod Circle.coeHom`); the rewrite direction of the even exponent;
- 007–009:
  - `hatchAngle` and `norm_sub_le` are ambiguous with the opened Whitehead namespace, so those opens are now
    selective;
  - `set` abbreviations did not reach the `let`-bound `G`, so the proof uses a generic lemma instead;
  - one rewrite direction was wrong;
- 011: expanded terms against let-bound names, resolved by restating the guard equation.

Probe 014 was the audit draft. The official audit only removes one unused binding from it.

## Audit (`AuditTypeIIRamifiedHatch-001`)

- **Origin of names.** The six frozen targets come from their own modules, and every consumed original from its true
  module:
  - the phase: `phaseExponent` and `innerPhaseExtension` (HostNormalPhase);
  - the charts: `childPhase`, `childC_ne` and `angleH_apply` (DesignOpenCharts);
  - the predecessor's `conjIf`, `hatchMap`, `hatchParam`, `diskUinv`, `phase_unclamped`, `childA_eq`, `childC_eq`,
    `successor_holds`, `inverse_holds`, `hatchMap_injective`, `guard_iff`, `angle_θ₀` and `norm_diskUinv`;
  - the trace: `descPiece` and `toPair_injective`;
  - the tube: `slice_generic`, `norm_tubeChart_le_seventeen_sixtyfourths`, `tubeChart_arcI/III`, `WI_of_ge`,
    `arcMap`, `AI`, `AIII`, `tubeChart`, `frameInv`, `frameMap_frameInv`, `norm_frameMap`, `lq` and `norm_lq`.
- **std3 and safety.** All 106 owned declarations pass std3, including generated ones, with no
  unsafe/partial/implementedBy.
- **Exact types.** All six proofs have exactly the frozen types.
- **Direct consumption.** 46 pairs are checked, following auxiliary proofs. They include:
  - the components and the child BOTH consume the SAME `successor_holds` and `guard_iff`;
  - the child consumes the SAME `inverse_holds`;
  - the components consume `slice_generic`, the `17/64` norm lemma and the arc lemmas;
  - the phase product consumes `phase_unclamped`.
- **Definitional equivalence.** All three raw ↔ full literal equivalences are reproved in the official audit, by
  `Iff.rfl`, with the standard axioms only.
- **Owned supplier frontier.** 23 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87362 names and 1005 project modules. Three supplier-internal "Shrink"
  modules are reported, as before.

## Commits

| commit | content |
|---|---|
| `6a4aa5180` / `c155f1d11` | ACK, environment, frozen raw and literals (`-001`), and the review request |
| (this commit) | The four Core modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `262a7cb02` is an independent source review of the raw targets, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

This task does not claim any of the following:
- a small phase for every valence (`Budget_k < 1` is a visible hypothesis, automatic only for `n ≤ 9`);
- survival of the components at all depths;
- contraction, diameter or singletons across depths;
- radial-tree identification, hairs, the mapping cylinder and Lemma 8.1;
- Casson standardness, DET or Poincaré.

**Next consumer, per root.** The refined label: original port × source component (`b`). Each component point now has
the explicit child parameter `(−σ_b, c)` for the next original `relStd` step, and the relevel must use this refined
index before the final height choice.

The original 4D topological Poincaré theorem remains INCOMPLETE.
