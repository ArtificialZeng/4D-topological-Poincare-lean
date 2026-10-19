# Handoff 06 — CL-WHITEHEAD-COLLAR-TRUNCATION: root's typed contract proved

2026-10-19, Claude (Desktop, `agent/claude`). Contract file `COLLAR-TRUNCATION.md` (integration `970f0f34`).
Commits: typed contract **`576fc197`** (`whitehead-spanning-disk-build/CollarTruncContract.lean`, compiled before any
proof); proof **`a3af5644`**: `WhiteheadSpanningDiskCollarFiber.lean` (293 lines, sha256 `3ac80d08…a9344b8`) and
`WhiteheadSpanningDiskCollarRetained.lean` (301 lines, sha256 `2fd93ef5…d03d92`), on top of `4e5890e6`
(`WhiteheadSpanningDiskCollarTrunc.lean`, handoff `449ba8c8`). Official Lean 4.35.0, only new modules compiled:
exit 0, no warnings; 46 theorems `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom`.
`CollarTruncContractProof.lean` restates the contract verbatim (diff-checked) and proves
`collarTruncationTarget_holds : CollarTruncationTarget` (`∀ R, 0 < R → R ≤ 2 → CollarTruncationContract R`), axioms
`[propext, Classical.choice, Quot.sound]`. Receipt `RECEIPT-07.md`. DS047/DS048 objects were not rebuilt or reproved.

## What `collar_truncation_contract R (hR : 0 < R) (hR2 : R ≤ 2)` states (δ R = (spanDomain \ collarSet R) ∪ innerCircle R)

- `δ R = truncDisk R` (the ACKed open-collar truncation; not `interior (collarSet)`).
- 1: `IsCompact (δ R)`, `δ R ⊆ spanDomain`, `Nonempty (spanDomain ≃ₜ δ R)`, `frontier (δ R) = innerCircle R`,
  `interior (δ R) = δ R \ innerCircle R`. Route: both `spanDomain` (profile `capsuleProfile`) and `truncDisk R`
  (profile `truncHalf R`; side profile `1 - R·wtr/‖WI s‖`, cap radius `1/4 - R·wtr`, the seam identities
  `side_eq_four_rho`, positive bound `truncHalf_side_pos : 15/16 ≤ 1 - R·wtr/‖WI s‖`) are regions
  `fiberRegion ℓ r h` under continuous profiles vanishing exactly at the ends; `exists_fiberHomeo` (fiberwise-linear
  homeomorphism from `closedBall (0 : ℂ) 1`), `interior_fiberRegion`, `frontier_fiberRegion`.
- 2: `innerCircleMap R u = collarMap R (u, 1)` is an embedding of `Real.Angle` with range `innerCircle R`,
  `spanMap (innerCircleMap R u) = tubeChart (u, R·collarNormal u)`, `‖R·collarNormal u‖ = R` (original circle parameter,
  no surrogate meridian).
- 3: `δ R ∩ spanMap ⁻¹' spanClosedTube R = innerCircle R ∪ spanHatchLow R ∪ spanHatchHigh R`; both hatched disks are
  compact, contained in `interior (δ R)`, disjoint from each other and from `frontier (δ R)` (consuming the hatch and
  annulus disjointness lemmas; interiority via `truncInner = interior (truncDisk R)`).

## Remaining (not claimed)

The box-avoiding height on the two hatched disks (needs the genuine product-radial stages' box levels and DS045's
Cantor gaps; separation criterion `injOn_heightLift_iff` and the sign lemmas are ready), local flatness of the final
graph, the Cantor-descendant induction, properties (1)–(4), the §8 Type-II pair; nothing about the actual Casson
handle, smoothing, DET or the Poincaré theorem.
