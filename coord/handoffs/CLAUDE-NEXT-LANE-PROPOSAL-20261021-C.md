# Claude proposal C (2026-10-21) — the next exact native contract after CL-NATIVE-EQUAL-INDEX-STAGE (`eba288b48`)

**Status: proposal only. Nothing is started.** The stage packet says: "no larger unassigned stage until a precise
next contract". This file supplies that contract for root to accept, split or reassign. Claude is available in the
same session.

## Consumer chain

`exists_nativeStageInv_all` / `exists_nativeEqualIndexStage_of_original` (`eba288b48`) give, for ONE actual
`D'`, `F'`, the processed-point invariant at `S = crit₁`. The native all-pairs theorem still needs reference
`EqualIndexPosition.lean` lines 1077–1572. Its family 2 (positive-time arm avoidance) is the input of native
`leftSphere_direct` (reference 1581, lines 1584–1586), and from there of `nativeGoodPair` and 0/1 cancellation.

## Exact native targets (with an actual `F` threaded through, as in `NativeStageInv`; no Boundaryless)

| # | reference | native target | expected inputs |
|---|---|---|---|
| A1 | 1077 `exists_leftTube_subset_open` | the same statement; chart-level, no flow | compactness of the left model sphere; generic |
| A2 | 1105–1117 `halfBalls`, `isClosed_halfBalls`, `mem_halfBalls_iff` | the same; generic | `isCompact_halfBall` (generic, reference 398) |
| A3 | 1118–1134 invariant half-ball level / inclusion | `NativeStageInv.f_mem_of_mem_halfBall`, `.halfBall_subset_smallBall` | my `smallBall_level` |
| A4 | 1135 `exists_pair_tube` | for `hD : NativeStageInv D₀ F₀ D F crit₁ crit₁ ε`, index-one `q < q'`: `∃ δ₀ > 0, ∀ δ ∈ (0, δ₀]`, Disjoint(`F.flow (g q + ε - (g q + 33ε)) '' (χ_q '' D.rightTube q ε δ)`, `F.flow (g q' - ε - (g q + 33ε)) '' (χ_q' '' D.leftTube q' ε δ)`) ∧ `∀ y ∈ D.leftTube q' ε δ, ∀ s ∈ Icc 0 (g q' - ε - (g q + 33ε)), F.flow s (χ_q' y) ∉ D.halfBalls` | `RelativeGradientFlow.exists_tube_disjoint`, `F.continuous_flow`, A1, A2, invariant fields `.disjoint` / `.arm` |
| A5 | 1199 / 1212 tube level lemmas | the same; generic | — |
| A6 | 1224 `exists_gradientLikeStrip_disjoint_tubes` | `∃ E FE ρ`, the reference conclusion with `FE` in place of `E.flow`, PLUS end tangency, `E.V = D₀.V` on both physical ends, and `FE = F₀` on the ends | DS172 `exists_uniform_shrink_native` (physical-end field control), `relative_flow_eq_of_agree` with `O = halfBallsᶜ` open (A2), A4 |
| A7 | 1327 `no_ball_of_tube_point` | the same, for the actual `FE` | the reference proof's flow-exit analysis; likely DS173-style (`exists_exit_asc`, level laws) |
| A8 | 1384 `exists_allPairs_of_setup` | from `NativeStageSetup D₀ crit₁ ε`: `∃ E FE r'` with both reference families for `FE`, end tangency and end equalities | my stage + A6 + A7 |
| A9 | 1498 `exists_gradientLike_allPairs` | from the ORIGINAL `D`: `hg`, `htan`, `hint`, `hinj`, `hidx` | DS174 + my CP3 + A8; `hinj` and `hidx` stay honest outstanding inputs |

## Suggested split (root decides)

- **Claude.** A1–A6 and A8–A9. They continue my stage invariant and need no new flow-exit mathematics.
- **DeepSeek, or Claude after it.** A7 (`no_ball_of_tube_point`), the arm-type trajectory analysis closest to DS173.
- **Nothing duplicated.**
  - DS172's shrink and DS173's arm lemma/flow comparisons are consumed, not reproved.
  - DS174's ε selection is consumed via CP3.
  - Codex's slab atlas, common-ε bridge and raw-vs-corrected 4D geometry are untouched.

## Not claimed

The bridge, cancellation, working-level SC, a proper product, Poincaré.
