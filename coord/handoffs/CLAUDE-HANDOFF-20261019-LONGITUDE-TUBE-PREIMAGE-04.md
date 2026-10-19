# Handoff 04 — CL-WHITEHEAD-TUBE-PREIMAGE: hatched disks, typed contract, embedded collar annulus (complete)

2026-10-19, Claude (Desktop, `agent/claude`). Task file integration `a48b3bed`
(`coord/dispatch/claude-whitehead-longitude/TUBE-INTERSECTION-TASK.md`), ACK `83567075`. Commits:

- **`9ecd6798`** — `WhiteheadSpanningDiskTubeHatch.lean` (320 lines, sha256 `55a960e0…3ec87d`): the two interior disks.
- **`8220d83d`** — `whitehead-spanning-disk-build/CollarContract.lean`: root's typed contract as `Prop` definitions
  (typechecks, no proof), with one extra conjunct `(τ p).1 = p.1`.
- **`2a82ee1a`** — `WhiteheadSpanningDiskTubeCollar.lean` (845 lines, sha256 `42b646bf…eb8b7`): the embedded collar
  annulus and the full contract; `CollarContractProof.lean` proves `CollarPatternTarget`.

Official Lean 4.35.0, only new modules compiled: exit 0, no warnings, for both files. Axioms: 23 (hatch) + 70 (collar)
terminals and `collarPatternTarget_holds`, all exactly `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/
`axiom`. Receipts `RECEIPT-04.md`, `RECEIPT-05.md`, `axioms-run-04/05.txt`, `collar-contract-proof-run.txt`.
Radius regime: every statement holds for `0 < R ≤ 2` (contains root's `0 < R ≤ 1`); no smaller radius was needed.

## Hatched disks (root's literal definitions, `0 ≤ R ≤ 2`)

`spanHatchLow R = (z ↦ (1/8 + wtε·wtr·Re z, 4·wtr·Im z)) '' closedBall 0 R`,
`spanHatchHigh R = (z ↦ (2π - 1/8 - wtε·wtr·Re z, -(4·wtr·Im z))) '' closedBall 0 R`.

- `spanHatchLow_eq`, `spanHatchHigh_eq`: equal to `hatchA R`, `hatchB R` of the exact pattern `d2563b1d`.
- `spanMap_image_spanHatchLow : spanMap '' spanHatchLow R = tubeChart '' ({(cA : Angle)} ×ˢ closedBall 0 R)` and
  `spanMap_image_spanHatchHigh` with `cB`: EXACTLY the original normal cross-sections at the tips of hooks A and B
  (pointwise `spanMap_hatchLow_apply : spanMap (1/8 + wtε·wtr·Re z, 4·wtr·Im z) = tubeChart (cA, z)`, `‖z‖ ≤ 2`).
- `isCompact_*`, `isClosed_*`, `*_nonempty`, `*_subset_spanInner`, `disjoint_spanHatchLow_spanEdge`,
  `disjoint_spanHatchHigh_spanEdge`, `disjoint_spanHatchLow_spanHatchHigh`, `spanHatch*_not_mem_collars`.

## Collar annulus (`0 < R ≤ 2`)

`collarNormal : Real.Angle → ℂ` is the inward unit normal of the clasp disk in source coordinates
(`frameInv (AI θ) false (-WI θ/‖WI θ‖)` on arc I, `frameInv (AIII θ) true (WI θ/‖WI θ‖)` on arc III, `-1` on both hooks;
the four wall values agree, glued on the circle by `AddCircle.liftIco`, `continuous_collarNormal`, `‖·‖ = 1`).
`collarTau R (u, v) = (u, v·R·collarNormal u)`; `collarMap R (u, v)` is the unique collar point over
`tubeChart (collarTau R (u, v))` (explicit points `collar_arcI/III`, `collar_hookA/B`; root's radial candidates).

`exists_original_tube_collar_pattern (R) (hR : 0 < R) (hR2 : R ≤ 2) : ∃ c τ, IsEmbedding c ∧ Continuous τ ∧
range c ⊆ spanDomain ∧ c '' {v = 0} = spanEdge ∧ (∀ p, spanMap (c p) = tubeChart (τ p)) ∧ (∀ p, (τ p).1 = p.1) ∧
(∀ p, ‖(τ p).2‖ ≤ R) ∧ (∀ p, v = 0 → τ p = (p.1, 0)) ∧ (∀ p, v = 1 → ‖(τ p).2‖ = R) ∧
spanDomain ∩ spanMap ⁻¹' spanClosedTube R = range c ∪ spanHatchLow R ∪ spanHatchHigh R ∧ (three disjointness facts)`,
with `c = collarMap R`, `τ = collarTau R`. Key lemmas: `injOn_spanMap_collarSet` (a clasp pair never lies wholly in
the collars), `isCompact_collarSet`, `continuous_collarMap` (through the closed embedding `collarSet ↪`),
`isEmbedding_collarMap`, `collarMap_image_zero`, `exists_collar_param`, `range_collarMap`.

## Not claimed; next consumers

- The truncated disk: root's caution is right that `spanDomain \ interior (range c)` keeps the outer edge; the
  natural `δ = (spanDomain \ range c) ∪ c '' {v = 1}` (equivalently the closure of `spanDomain \ range c`) with boundary
  the inner circle `c '' {v = 1}`, and `δ` as a closed disk, are not yet proved.
- The level function on `δ`: values outside the box levels on the two hatched disks with the signs of
  `spanHeight_clasp_neg/_shift_pos`, the edge inside the box levels, and clasp separation (`injOn_heightLift_iff`).
  Its numerical radial interval must come from the genuine product-radial stages and DS045's Cantor gaps.
- Local flatness of the final graph, descendants/Cantor induction, properties (1)–(4), the §8 attaching pair, and
  anything about the actual Casson handle, DET or the Poincaré theorem.
