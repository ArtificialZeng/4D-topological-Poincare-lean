# LEAD-011 first leaf: §9 relative pair reduction (author report)

Author: Claude proof engineer (LEAD-011).
Status: AUTHOR_COMPILED, and the all-owned gate PASSES. No independent review has been done yet.

## Result

`Poincare4D.CassonPairReduction.cassonPairReduction :
   Poincare4D.CassonPairReductionTargets.cassonPairReductionTarget`

- This is the frozen raw target: `∀ T, CompactifiedBetaData T → CandidatePairStandard T` on the ACTUAL
  candidate Casson handle `CandidateCassonSpace T`, with the literal `attachingMap` and
  `standardAttachingMap`.
- The target was frozen at `c1fbf9c86`. `source/CassonPairReductionTarget.lean` still has sha256
  `b55c7f69e5726b5c9d6fa536591f01ac9c82067fba17df9f6a51b46dc65a947b` (`shasum -c TARGET_FREEZE.sha256` OK).
  It was not edited.
- The proof was committed at `652999694` in `source/CassonPairReduction.lean`
  (sha256 `be284794a070e7d9…`).

Proof outline:
1. `exists_interiorHomeomorph`. `f` is surjective, because β is surjective and `f nX = nH`.
   - Let `S = {nX} ∪ jX(W ∖ ∂⁻)`. Its complement is open, as the image of an open set under the open
     embedding `val ∘ jX`.
   - Let `C = f '' S`. C is closed because it is the compact image of the closed set S.
   - Each fibre over C is a singleton (`fiber_compCollar`, using `saturated_collar` and injectivity on W),
     so `Disjoint C (SingularValues f)`.
   - `CountableSphereShrinking.exists_homeomorph_fixing_closed_of_finite_largeFiberValues` then yields
     `e ≃ₜ` with `e = f` over C.
   - Hence `e nX = nH`, and `e` restricts to `Φ : CHInterior ≃ₜ HInterior` with `Φ = β` on W.
2. `pairStandard_of_interiorHomeomorph` glues the two maps. It uses β near ∂⁻ (on `interior W`) and Φ
   off ∂⁻.
   - The inverse uses the collar inverse of the embedding `β|W` (on `interior (β '' W)`) and Φ⁻¹ elsewhere.
   - Both attaching regions are closed: `isClosed_HAttach` holds, and `CHAttach = β⁻¹ HAttach`.
   - Continuity is checked pointwise on these two open covers.
   - The image of the attaching region is exact, by `pair` and the surjectivity of β.

The `null` and `nowhereDense` fields are used only by the shrinking theorem. No field is
redundant with the conclusion, and nothing is assumed beyond the frozen structure.

## Receipts

All were built with official Lean 4.35.0 via `environment/build.py`, under its RSS/time watchdog. The
build script was unchanged, since it already allowed this module and its audit.

| Attempt | Exit | Peak RSS | Notes |
|---|---|---|---|
| `build/CassonPairReduction-001` | 1 | 3.3 GB | FAILED, kept. The failures were a docstring placed before `open … in`, and a `congrArg Subtype.val` elaboration on the wrong subtype. Its log is committed. |
| `build/CassonPairReduction-002` | 0 | 3.3 GB | Empty log. olean `bfba1f8d5597…`. |
| `build/AuditCassonPairReduction-001` | 0 | 3.65 GB | See below. |

The audit prints:
- `CASSON_PAIR_REDUCTION_ALL_OWNED_STD3_SAFETY_PASS`. It covers 83 declarations across the owned
  modules `CassonPairReductionTarget` (41) and `CassonPairReduction` (42), private and generated ones
  included. All of them use only `propext`, `Classical.choice` and `Quot.sound`. There are no owned
  axioms and nothing unsafe, partial or implementedBy.
- `CASSON_PAIR_REDUCTION_EXACT_ORIGINAL_RAW_CONSUMER_PASS`. This is an independent `example` of the
  target by name, plus `exact_original_raw_pair_reduction` stated fully unfolded on
  `CandidateCassonSpace`/`attachingMap`/`standardAttachingMap`. Its axioms are std3.
- The gate also checks that these declarations come from their original modules:
  - the target and `CompactifiedBetaData` from `CassonPairReductionTarget`;
  - `CandidatePairStandard`, `CandidateCassonSpace` and the attaching maps from `CandidateTargets`;
  - the consumed shrinking theorem from `CountableSphereShrinking`.

## Honest scope

This is a **Core conditional reduction**. It is not Theorem 1.1, not CH
(`candidate_cassonHandle_standard`), not DET and not the original theorem. The data
`CompactifiedBetaData T` are not produced anywhere yet. Producing them is the whole remaining lane:
- the design and gaps⁺;
- the quotient comparison;
- Edwards 8.1/8.3 shrinking;
- properness, nullity and nowhere density;
- the ℝ⁴ recognition of int CH.

See `../casson_lane_plan/PLAN.md`.

In addition, PLAN node FR records an open risk. The candidate glues children with the raw marking,
and it is unproved that this marking is Freedman's zero framing. If it is not, the CH Prop
may be false for some trees, so FR should be settled before XL work on design and shrinking.

## Next dispatchable Casson leaves

Details are in PLAN §3.
1. **FR framing audit (M).** Show that the candidate's infinite child marks equal the corrected
   zero-framed marks, or report the counter-premise.
2. **B-JH (S)**, unconditional: `∃ nH, Nonempty (HInterior T ≃ₜ {p : DiagramSphere // p ≠ nH})`,
   by stereographic projection.
3. **A0 + BETA-ASM (M)**, Core reductions:
   - A0: `CompactifiedBetaProducer → candidate_cassonHandle_standard`;
   - BETA-ASM: properness, int CH ≅ ℝ⁴, null and ND, which together give `CompactifiedBetaData`.
4. **O1 (L).** A countable-null relative shrinking theorem with domain `OnePoint (CHInterior T)`. It
   would remove the Thm 2.1 input.
5. **DES type freeze and the Mitosis Thm 4.4 statement (M/L)**, then **design completion with gaps⁺
   (XL)**.
6. **Edwards 8.1/8.3 actual α shrinking (XL)**, on the frozen DES type.
