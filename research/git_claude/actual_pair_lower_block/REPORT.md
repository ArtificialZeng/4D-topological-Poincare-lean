# REPORT — CL-ACTUAL-PAIR-LOWER-BLOCK (LB-2)

**Status: PROVED exactly as frozen.**
- Theorem: `Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds : pairLowerBlockTarget`.
- Frozen target: sha256 `94f7b1da…`, freeze `cbeb05a6a`.
- Proof commit `a7f85f435`. Gate `GatePairLowerBlock-001`: exit 0, std3.

## What is proved

For the SAME telescope, premises and witnesses as LB-1 (`ac875fc56`), and for EVERY admissible `ψ`:

1. **Retained (top level).** The SAME `H₂` satisfies two laws:
   - ends: `H₂ z ∈ bottom ↔ C₂.homeo z ∈ bottom`, and likewise for `top`;
   - deep part: `g x ≤ c₂ − b₂ → H₂ (lowerCopy x) = x`.
   Both come from the SAME strong-N3 call; LB-1 had discarded them.
2. **New, inside LB-1's `Gl` scope.** Under LB-1's isolation premise and ONE further premise on the ORIGINAL data,
   `AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂` (no critical value of `g`, `f₀`, `f₁` in `(c₂ − η₂, c₂)`):
   - both literal pieces of `Lconf` lie on the TOP level `c₂ − δ₂` of the ORIGINAL lower set. These are the 2-handle
     attaching region `C₂.attaching (face₂)` and the pulled-down `ψ`-moved points `y₃`;
   - there is ONE produced ORIGINAL band transport `B` on `[c₂ − δ₂ − εL, c₂ − δ₂ + εL] ⊆ (c₂ − η₂, c₂)`;
   - there is a compact `Zlow ⊆ C₂.lowerSet`, off the ends, with `Ψlow : Zlow ≃ₜ BOX`,
     `BOX = slab Base ∩ {‖a‖ ≤ 2, ‖c‖ ≤ 2}`. On it:
     - level law: `g = c₂ − δ₂ + εL · t`;
     - explicit collar: `Ψlow (B.flow y τ) = (base of Gl y, −τ/εL)` for `y ∈ Lconf`, `τ ∈ [0, εL]`;
     - `Ψlow` EXTENDS LB-1's `Gl`;
     - frontier: the part over the OPEN box `{−1 < t, ‖a‖ < 2, ‖c‖ < 2}` is `O ∩ {g ≤ c₂ − δ₂}` for an OPEN
       `O ⊆ W`.

No `Ψ` is used. `ψ` and the moved singleton stay premises.

## Why the retained laws were necessary

From LB-1's exports alone, `y₃`'s level is undetermined. `H₂` and `L` are existential homeomorphisms whose exported
laws concern only the 2-cell and `H₂ ∘ L⁻¹`. A homeomorphism of these manifolds with corners can carry a point of the
bottom END of the lower set onto the LEVEL boundary `{g = s}`, across the corner, without violating any exported
law.
- So the proof replays whole3 ONCE (`spec/gen_replay.py`, `spec/REPLAY_DELTA.diff`). It keeps strong N3's `B₂`,
  `H₂` formula and `H₂` deep law, and derives the ends law from `B₂.dynamics.ends`.
- The LB-2 proof is LB-1's accepted proof text with whole3⁺ as its supplier (`spec/gen_proof.py`,
  `spec/PROOF_DELTA.diff`). All edits are asserted single-occurrence edits.

## Proof architecture (`source/PairLowerBlockTools.lean`, all generic in the ORIGINAL `W`)

- `hasInvarianceOfDomain_nativeModelSpace`: invariance of domain for `ℝ⁴ × ℝ¹`, from DG's Brouwer-based
  `invariance_of_domain_isOpen_image_of_finrank_eq`.
- `isOpen_range_of_pt`: a continuous injection of an open subset of the model `Pt` into `W` has open range, via DG's
  `isOpen_range_of_isOpen_of_continuous_injective`, which is valid for manifolds with boundary.
- `level_eq_of_boundary_pullback`: the top level of `y₃`.
  - `y₃ q` is off the ends: `a₃` is off the ends (`Hc 1`, `ψ` fix the ends, `B₃` keeps them, the 3-cell is
    interior), then the retained ends law and `C₂.ends` apply.
  - If `g (y₃ q) < c₂ − δ₂`, then `H₂ ∘ lowerCopy` sends an open chart ball injectively into `{g ≤ s}`. Its image is
    open in `W` and contains `a₃`, yet `B₃.flow a₃ (−t)` has `g = s + t > s` and tends to `a₃`.
- `cut_face_level`: the attaching face is at `c − δ`, by `cellMap_lower_iff` and continuity along `(r • x, y)`,
  `r → 1⁻`.
- `exists_lower_collar`: `Φ p = B.flow (Gl⁻¹ (p.base, 0)) (−εL · p.t)` on the strip `{‖a‖, ‖c‖ ≤ 2, |t| ≤ 1}`.
  - On compact `BOX` it is a closed embedding, which gives `Zlow`, `Ψlow` and the level and collar laws.
  - On the OPEN box it has open range by invariance of domain, which gives the frontier law.
- The band: `exists_original_morse_smooth_level_transport` from the new premise; `εL = min(δ₂, η₂ − δ₂)/2`.

**No topological regular-neighbourhood, collaring or transversality theorem is used, so nothing is escalated.** The
gate checks that no such name occurs in the 69586-constant producer closure. The only topological input beyond
point-set topology is DG's invariance of domain (Brouwer).

**Construction note.** The ACK phrase "from the explicit `C₂` chart and the pulled-down `ψ`-moved tube" is realized
as follows:
- `Lconf` is exactly those two pieces, LB-1's literal sets;
- the 5D collar comes from ONE original band flow;
- the only identification used is LB-1's `Gl`.
No separate product structure of the `Ts` tube is needed.

## Receipts (environment `e60082ab`; watchdog 8 GiB / 600 s, see `FREEZE.md`)

| receipt | exit | peak | notes |
|---|---|---|---|
| `PairLowerBlockTarget-001` | 0 | 4.55 GB | frozen |
| `PairLowerBlockRaw-001` | 0 | 4.59 GB | frozen |
| `Whole3RetainedTarget-001` | 0 | 4.54 GB | helper statement |
| `Whole3Retained-001` | **1** | 4.52 GB | kept failure record: missing namespace open |
| `Whole3Retained-002` | 0 | 5.17 GB | the whole3⁺ replay, 100 s |
| `PairLowerBlockTools-001` | 0 | 3.84 GB | |
| `PairLowerBlock-001` | 0 | 4.99 GB | the proof, 88 s |
| `PairLowerBlockRetains-001` | 0 | 4.94 GB | expanded consumer |
| `GatePairLowerBlock-001` | 0 | 4.97 GB | all-owned gate |

All final receipts have zero warnings, and their `source_sha256` equals the committed sources.

**Gate** (`GatePairLowerBlock-001.log`):
- 61 owned declarations over 8 modules, all std3, no owned axiom or unsafe/partial/implementedBy declaration;
- `@exactRaw pairLowerBlockTarget_holds` compiles against the FROZEN raw consumer;
- `retains_lower_attaching_configuration`: LB-2 ⇒ LB-1's frozen target, dropping only Δ1/Δ2;
- AVOIDS the five N5-discharging producers;
- ABSENT from the import closure: the T1, whole3 and LB-1 theorems (all replayed) and L0;
- USES `whole3RetainedTarget_holds`, strong N3, the five new tools, DG invariance of domain,
  `exists_original_morse_smooth_level_transport`, `interior_cell_avoids_ends` and `boundary_eq_ends`.

Pins: `SUPPLIER_PINS.json`, with 14 non-owned imported modules resolved through the scope's `LEAN_PATH`, and 8 own
modules. Probes: `PROBE_PROVENANCE.md`, with 20 archived runs.

## NOT claimed

The `cp3` transfer, cancellation, the product, the original theorem. Everything stays conditional on:
- `ψ` and its moved singleton;
- LB-1's isolation premise;
- the new window premise.
