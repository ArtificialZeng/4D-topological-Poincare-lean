# REPORT — CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION

- Contract: integration `c5f25f7f4`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_smooth_piece_localization/`.
- Commits: ACK `46773c210`, freeze `444e962ef` (committed BEFORE the proof), proof `e95956e5f`.
- Status: AUTHOR_VERIFIED, permitting next development. No independent semantic acceptance is claimed.

## Theorem (full name and signature)

`Poincare4D.ActualSmoothPieceLocalizationProof.smoothPieceLocalizationTarget_holds :
Poincare4D.ActualSmoothPieceLocalizationNext.smoothPieceLocalizationTarget`
(`source/SmoothPieceLocalization.lean:23`). The named consumer through the frozen raw is
`Poincare4D.ActualSmoothPieceLocalizationProof.exact_consumer` (`:92`).

The statement, frozen in `source/SmoothPieceLocalizationTarget.lean`:

```
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type) [Finite ι]
  (n : ℕ) (sign : Fin n → Bool) (c : ι → ChartIndex n) (D : ι → Set E) (f : ι → E → Ambient)
  (i : ChartIndex n) (K : Set Ambient),
  (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
  ∀ (hfs : ∀ j, f j '' D j ⊆ sourceSet (c j)), IsCompact K → K ⊆ sourceSet i →
  ∃ (D' : ι → Set E) (b : ι → E → Ambient) (hD : ∀ j, D' j ⊆ D j)
    (hb : ∀ j x, x ∈ D' j → b j x ∈ sourceSet i),
    (∀ j, IsCompact (D' j)) ∧
    (∀ j, b j = transition sign (c j) i ∘ f j) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧
    (∀ j, b j '' D' j ⊆ K) ∧
    (∀ j x (hx : x ∈ D j), x ∈ D' j ↔
      chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) hx)⟩ ∈ chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
    (∀ j x (hx : x ∈ D' j), chartMap sign i ⟨b j x, hb j x hx⟩ =
      chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) (hD j hx))⟩) ∧
    (⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (b j '' D' j))) =
      (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∩ chartMap sign i '' (Subtype.val ⁻¹' K)
```

The objects are the ORIGINAL `FiniteKinkPlumbing.Space sign` and the canonical
`FiniteOrientationTransitions.ChartIndex/sourceSet/chartMap/transition`. The only inputs are:
- compact `D j`;
- C∞ `f j`, with `f j '' D j ⊆ sourceSet (c j)`;
- compact `K ⊆ sourceSet i`.

There is no localization, cover, margin, move, image-equality or regularity input. Empty pieces and `E = ℝ` are
included, because `E` is arbitrary and `D j` may be empty.

## Proof (generalizing the cf1c23d39 same-point restriction)

1. `C := chartMap i '' (val⁻¹' K)` is compact (cf1c23d39 `isCompact_chartImage`), hence closed in the T2 original
   quotient (`FiniteKinkPlumbing.instT2Space`).
2. The ORIGINAL chart readout `g j : D j → Space`, `x ↦ chartMap (c j) ⟨f j x, hfs …⟩`, is continuous on the `D j`
   subtype. No globally defined chart map is needed.
   - `D' j := val '' (g j ⁻¹' C)` is the closed preimage in the compact space `D j`, imaged by `val`. It is compact and
     lies in `D j`.
   - Membership (4) holds by definition.
3. `b j := transition sign (c j) i ∘ f j` is C∞ (cf1c23d39 `transition_contDiff`).
4. For `x ∈ D' j`, take `q ∈ val⁻¹' K` with `chartMap i q = chartMap (c j) ⟨f j x,_⟩`. Canonical
   `chartMap_overlap_transition` gives `(q : Ambient) = b j x` EXACTLY. Hence (3) and the mark (5).
5. Union equality (6):
   - `⊆`: by the mark, together with `q ∈ val⁻¹' K`.
   - `⊇`: a point `chartMap (c j) ⟨f j x,_⟩ ∈ C` has `x ∈ D' j` by (4). It is `chartMap i ⟨b j x,_⟩` by (5).

There is no mathematical obstruction, and the target needed no change.

## Correction recorded (support-cover handoff `b3f9f9257`)

`06f377a51` proves that the UNION of the inner balls covers the whole intersection `A ∩ range nativeBand`, NOT that
each ball contains it. The `b3f9f9257` HANDOFF sentence that per-chart old-intersection localization into
`ball c ρ₁` "is supplied for the WHOLE `A ∩ range nativeBand` by (3)" is therefore WITHDRAWN as a per-chart premise.
Root owns the target-core / incoming-region / margin step and the finite induction. The proved support-cover statement
itself is unchanged.

## Evidence

- **Official 4.35 builds.** Command, e.g. for the proof:
  `lean -DautoImplicit=false -DmaxHeartbeats=8000000 --root=<scope>/source <scope>/source/SmoothPieceLocalization.lean -o <scope>/objects/SmoothPieceLocalization.olean`,
  with LEAN_PATH = my `cf1c23d39` environment verbatim, own objects prepended. All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `efe8efae…` | `3e3110d3…` |
  | Raw-001 | `4af7e4c5…` | `aaed6461…` |
  | Proof-001 | `d0fd946b…` | `d4883933…` |
  | Gate-001 | `26d85a4b…` | `392716da…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `06f377a51` gate:
  - ALL7 owned declarations (private 0, generated 2: `_proof_k`);
  - every owned declaration std3, with no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 28,370, no unsafe constant;
  - `@exactRaw`;
  - 7 direct USES: `transition_contDiff`, `isCompact_chartImage`, `chartMap_overlap_transition`, `transition`,
    `chartMap`, `isOpenEmbedding_chartMap`, `instT2Space`.
- **Efficiency clause.** There is no whitelist, census or rebuild.
  - The ONE direct pin is my `cf1c23d39` `AnnulusOneChartLocalization`: its olean equals its receipt, and its source
    equals both the commit blob and the live file.
  - Canonical stable435 modules and Mathlib are used directly.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–005. Runs 002 and 003 failed with ordinary declaration/import errors and
  are retained.

## Not claimed

- target-core clearing and finite composition (root);
- changed-`C_j` Casson arcs;
- framing, 4.2/4.3, infinite Casson, DET;
- the original theorem, which is OPEN.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
