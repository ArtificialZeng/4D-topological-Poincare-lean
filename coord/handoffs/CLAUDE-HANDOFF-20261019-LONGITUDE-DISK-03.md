# Handoff 03 — CL-WHITEHEAD-LONGITUDE-DISK: exact intersection of the clasp disk with the original tube

2026-10-19, Claude (Desktop, `agent/claude`). Proof commit **`d2563b1d`** (after `8633fec3`, `fdaf5cd2`; handoffs
`439f53a6`, `7deb6267`). New file only: `research/git_claude/shrinking/WhiteheadSpanningDiskTube.lean` (613 lines, sha256
`283bba04…f67fc`, imports `WhiteheadSpanningDiskHeight`). Official Lean 4.35.0: exit 0, no warnings. All 17 terminals:
`[propext, Classical.choice, Quot.sound]`; receipt `whitehead-spanning-disk-build/RECEIPT-03.md`, `axioms-run-03.txt`.

## Source correspondence

Freedman p. 407: "each `Δ^j_k ∩ (⋃ b)` consists of a collar `c^j_k` on `∂Δ^j_k` and various closed subdisks `ω`";
Diagram 6.1 "hatched region = preimage of `⋃ b`". Here `b = tubeSet R = tubeChart '' (univ ×ˢ closedBall 0 R)` is the
ORIGINAL unshifted tube (the existing unshifted product charts `child₀D` use `R = 2`).

## Main theorem (namespace `Poincare4D.BingShrinking.Whitehead`)

`spanMap_mem_tubeSet_iff (hR0 : 0 ≤ R) (hR : R ≤ 2) (hp : p ∈ spanDomain) : spanMap p ∈ tubeSet R ↔
  p ∈ collarI R ∨ p ∈ collarIII R ∨ p ∈ collarA R ∨ p ∈ collarB R ∨ p ∈ hatchA R ∨ p ∈ hatchB R`, where (with
`spanA = -15/128`, `spanB = 2π + 15/128`, `wtr = 1/256`, `wtε = 1/32`):

- `collarI R = {p ∈ Ω | spanA < s < spanB ∧ (1 - t) ‖WI s‖ ≤ R·wtr}` (arc I), `collarIII R` the same with `1 + t` (arc III);
- `collarA R = {p ∈ Ω | spanB ≤ s ∧ (1/4 - R·wtr)² ≤ ((s - spanB)/wtε)² + (t/4)²}` (hook A),
  `collarB R = {p ∈ Ω | s ≤ spanA ∧ (1/4 - R·wtr)² ≤ ((spanA - s)/wtε)² + (t/4)²}` (hook B);
- `hatchA R = {(8192 (s - 1/8))² + (64 t)² ≤ R²}`: the lower sheet (`Re w = 0`) crosses the tube at the tip of hook A;
  `hatchB R = {(8192 (s - (2π - 1/8)))² + (64 t)² ≤ R²}`: the upper sheet (`Im w = 0`) crosses it at the tip of hook B.

Ingredients, all proved: the four original pieces at an arbitrary cross-section point `ζ` (`tubeChart_arcI`
`sW4 < σ < sW1 ⇒ tubeChart (σ, ζ) = arcMap WI AI false (ΘI σ) ζ`, `tubeChart_arcIII`, `tubeChart_hookA`, `tubeChart_hookB`
with the explicit `pHA`/`pHB` formulas); `coe_eq_cases` (equal angles, difference in `(-4π, 4π)` ⇒ difference
`-2π, 0, 2π`); `exists_hook_polar`, `hookA_param`, `hookB_param` (polar coordinates and hook source parameters);
`cap_radius_le`. Collisions with the other strand (`ΘI σ = s ± 2π`) are excluded because they would force
`|Re|` or `|Im|` of the frame vector to be `64 > R`.

## Consequences for the next consumer

- The interior of `Δ` meets the tube exactly in the two explicit hatched ellipses (for `R = 2`: `|s - 1/8| ≤ 1/4096`,
  `|t| ≤ 1/32`, and the same around `2π - 1/8`), on the lower and upper clasp branches respectively; the clasp-arc
  points `(1/8, 0)`, `(2π - 1/8, 0)` (`clasp_upper_end`, `clasp_lower_end`) are their centres.
- Removing the OPEN collars (strict inequalities) leaves `δ`, whose points over the tube are the collar inner edges
  (`‖ζ‖ = R`, on `∂ (tubeSet R)`) and the two hatched disks. So Freedman's level function must keep the collar inner
  edge within the box levels and leave the box levels on the hatched disks; `spanHeight_clasp_neg/_shift_pos` give the
  required signs (`hatchA` down, `hatchB` up), and composing `spanHeight` with any continuous nondecreasing `φ`, strictly
  increasing near `0` and constant beyond `±m`, keeps the clasp separation (`injOn_heightLift_iff`).

## Not claimed

`δ` as a disk and its edge as a longitude of `∂ (tubeSet R)` (next); the level function with prescribed values;
local flatness; Cantor values and descendants (DS045 owns the Cantor gaps); properties (1)–(4); anything about the
actual Casson handle or the original theorem.
