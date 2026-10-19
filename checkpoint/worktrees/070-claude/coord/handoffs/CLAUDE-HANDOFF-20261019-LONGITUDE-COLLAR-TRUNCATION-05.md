# Handoff 05 — CL-WHITEHEAD-COLLAR-TRUNCATION: the truncated original clasp disk

2026-10-19, Claude (Desktop, `agent/claude`). Live update in `TUBE-INTERSECTION-TASK.md` (integration `705def68`),
ACK `1fc9b070`. Proof commit **`4e5890e6`**: `research/git_claude/shrinking/WhiteheadSpanningDiskCollarTrunc.lean`
(1004 lines, sha256 `d596dc69…bd1617`, imports `WhiteheadSpanningDiskTubeCollar` of `2a82ee1a`). Official Lean 4.35.0:
exit 0, no warnings; all 66 theorems `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom`
(`whitehead-spanning-disk-build/RECEIPT-06.md`, `axioms-run-06.txt`). No existing source changed; DS047/DS048 not
reproved. Radius regime: `0 < R ≤ 2` throughout (contains `0 < R ≤ 1`); no smaller radius was needed.

## Definitions (namespace `Poincare4D.BingShrinking.Whitehead`)

- Open collars `openCollarI/III/A/B R`: the four proved collar inequalities with `<`
  (e.g. `openCollarI R = {p ∈ spanDomain | spanA < s < spanB ∧ (1 - t)‖WI s‖ < R·wtr}`).
- `truncDisk R = spanDomain \ (openCollarI R ∪ openCollarIII R ∪ openCollarA R ∪ openCollarB R)`.
- `truncRho R = 1/4 - R·wtr`, `truncLeft R = spanA - wtε·truncRho R`, `truncRight R = spanB + wtε·truncRho R`,
  `truncHalf R s` = `4√(ρ₀² - ((spanA - s)/wtε)²)` (`s ≤ spanA`), `1 - R·wtr/‖WI s‖` (sides),
  `4√(ρ₀² - ((s - spanB)/wtε)²)` (`spanB ≤ s`).
- `truncEdge R = {truncLeft ≤ s ≤ truncRight, |t| = truncHalf R s}`, `truncInner R = {strict, |t| < truncHalf R s}`.
- `truncParam R z = (truncS R (Re z), Im z · truncHalf R (truncS R (Re z)) / √(1 - Re z²))`, `truncS` affine onto
  `[truncLeft R, truncRight R]`.

## Proved

- `mem_truncDisk_iff`/`truncDisk_eq`: `truncDisk R = {truncLeft R ≤ s ≤ truncRight R ∧ |t| ≤ truncHalf R s}`;
  `continuous_truncHalf`, `truncHalf_left/right = 0`, `truncHalf_pos` inside.
- **Topological disk**: `exists_truncHomeo : ∃ e : closedBall (0 : ℂ) 1 ≃ₜ truncDisk R, ∀ z, ↑(e z) = truncParam R z`
  (continuous bijection from a compact space; continuity at `z = ±1` by squeezing with the vanishing half-height);
  `isCompact_truncDisk`; `truncParam_image_sphere : truncParam R '' sphere 0 1 = truncEdge R`,
  `truncParam_image_ball : truncParam R '' ball 0 1 = truncInner R`; `truncInner_subset_interior`.
- **Boundary = inner collar circle**: `truncEdge_eq : truncEdge R = collarMap R '' {p | p.2 = 1}` (explicit collar values
  `collarMap_arcI_eq`, `…_arcIII_eq`, `…_hookA_eq`, `…_hookB_eq`), and
  `spanMap_image_truncEdge : spanMap '' truncEdge R = tubeChart '' (collarTau R '' {p | p.2 = 1})`, the original tube's
  normal radius-`R` longitude (`‖(collarTau R p).2‖ = R` there).
- **Residual preimage**: `truncDisk_inter_preimage : truncDisk R ∩ spanMap ⁻¹' spanClosedTube R =
  truncEdge R ∪ spanHatchLow R ∪ spanHatchHigh R`; **truncated interior**: `truncInner_inter_preimage :
  truncInner R ∩ spanMap ⁻¹' spanClosedTube R = spanHatchLow R ∪ spanHatchHigh R` (this is the precise sense in which
  "the interior meets only the two hatched disks"; the untruncated interior of Ω also meets the collars).
- Hatched disks: compact, `spanHatchLow/High_subset_truncInner`, disjoint from each other and from `truncEdge R`.
- Bundle: `exists_truncated_original_disk (R) (hR : 0 < R) (hR2 : R ≤ 2)` with all the above conjuncts.

## Remaining (not claimed)

- The prescribed box-avoiding height on the two hatched disks (values outside the box levels, signs as in
  `spanHeight_clasp_neg/_shift_pos`, edge within the box levels, clasp separation via `injOn_heightLift_iff`): its
  radial interval must come from the genuine product-radial stages and DS045's Cantor gaps.
- Local flatness of the lifted graph; descendants and the Cantor induction; properties (1)–(4); the §8 Type-II pair;
  anything about the actual Casson handle, DET or the Poincaré theorem.
