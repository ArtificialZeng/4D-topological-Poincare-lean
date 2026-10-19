# Handoff 02 — CL-WHITEHEAD-LONGITUDE-DISK: radial height lifts (injectivity criterion, obstruction, explicit height)

2026-10-19, Claude (Desktop, `agent/claude`). Proof commit **`fdaf5cd2`** (on top of milestone 1 `8633fec3`, handoff
`439f53a6`). New file only: `research/git_claude/shrinking/WhiteheadSpanningDiskHeight.lean` (326 lines, sha256
`d6c30055…5dd2420`, imports `WhiteheadSpanningDisk`). Official Lean 4.35.0: exit 0, no warnings. All 18 terminals:
`[propext, Classical.choice, Quot.sound]`; receipt `whitehead-spanning-disk-build/RECEIPT-02.md`, `axioms-run-02.txt`.

## Proved (namespace `Poincare4D.BingShrinking.Whitehead`)

`heightLift H p : Ambient := ((p.1 : Real.Angle), H p, (p.2 : ℂ) * WI p.1)` — Freedman's `δ + θ(δ)` with the level `y`
of `Real.Angle × ℝ × ℂ` as the radial coordinate.

- `heightLift_eq_iff : heightLift H p = heightLift H q ↔ spanMap p = spanMap q ∧ H p = H q`;
  `continuous_heightLift`; `heightLift_mem_solidTorus` (`p ∈ Ω`, `|H p| ≤ 2`).
- **Criterion** `injOn_heightLift_iff H : InjOn (heightLift H) spanDomain ↔
  ∀ r ∈ Icc (-(1/8)) (1/8), H (r, 0) ≠ H (r + 2π, 0)` (any `H`, no continuity needed).
- `heightLift_image_spanEdge : (∀ p ∈ spanEdge, H p = y₀) → heightLift H '' spanEdge =
  range (u ↦ ((tubeChart (u,0)).1, y₀, (tubeChart (u,0)).2))`.
- **Root's one-sided obstruction, formal**: `not_injOn_heightLift_of_gt` / `_of_lt`: `Continuous H`, `H = y₀` on
  `spanEdge`, and `y₀ < H` (resp. `H < y₀`) on `spanInner` ⇒ `¬ InjOn (heightLift H) spanDomain` (IVT on
  `r ↦ H (r,0) - H (r+2π,0)`, signs from `clasp_lower_end`/`clasp_upper_end`).
- **Root's two-sided height** `spanHeight ε p = ε * x * (1 - x^2) * (1 - t^2)`, `x = (s - m)/w(t)`,
  `m = (spanA + spanB)/2 = π`, `w(t) = (spanB - spanA)/2 + spanCap t`: `continuous_spanHeight`,
  `spanHeight_of_mem_spanEdge` (zero on the whole edge), `abs_spanHeight_le` (`|h| ≤ ε` on Ω, `ε ≥ 0`),
  `spanHeight_clasp_lt` (`ε > 0`: `h (r,0) < h (r+2π,0)` on `[-1/8,1/8]`; key identity
  `x₂(1-x₂²) - x₁(1-x₁²) = 2π((π+1/8)² - 3r² - π²)/(π+1/8)³ > 0`), `spanHeight_clasp_neg` (`r ∈ (-1/8, 1/8]`),
  `spanHeight_clasp_shift_pos` (`r ∈ [-1/8, 1/8)`).
- `injOn_heightLift_spanHeight (hε : 0 < ε) y₀ : InjOn (heightLift fun p => y₀ + spanHeight ε p) spanDomain`;
  `continuous_heightLift_spanHeight`; `heightLift_spanHeight_image_spanEdge` (edge = original core at level `y₀`);
  `heightLift_spanHeight_mem_solidTorus` (`|y₀| + ε ≤ 2`).

## Mathematical point for the next consumer (not an error in the brief, a precise extra requirement)

The explicit `spanHeight` is a separation witness, not Freedman's `θ`. The interior of `Δ` crosses the core of the
tube exactly at the clasp ends (`Δ (1/8, 0)` = tip of hook A on the lower sheet `Re w = 0`, `Δ (2π - 1/8, 0)` = tip of
hook B on the upper sheet `Im w = 0`); there the sheets are transverse to the core (the hook tangents at the tips are
along `Re w`, resp. `Im w`), so they meet the 3-dimensional tube in small "hatched" disks around these two points of Ω.
With `y₀` the box's middle level and `ε` below the half-width of the middle levels, the lift stays in the box there,
so `d ∩ B ≠ ∂d`. The final level function must, as in Freedman's (b) p. 408, leave the box's levels on the two hatched
disks — downwards on the lower one and upwards on the upper one (the sign pattern of `spanHeight`). By
`injOn_heightLift_iff` its injectivity reduces to the clasp-pair separation only.

## Next proposed obligation (same scope, not started in Lean)

The exact tube-intersection pattern for the original tube `b_R = tubeChart '' (univ ×ˢ closedBall 0 R)`,
`0 < R < wtR`: `Δ⁻¹(b_R) ∩ Ω` = (a collar of the edge, explicit on arcs as
`t ≥ 1 - R·wtr/‖WI s‖`, resp. `t ≤ -1 + R·wtr/‖WI s‖`, and on the hook caps) ∪ (two explicit hatched ellipses around
`(1/8, 0)` and `(2π - 1/8, 0)`; at the tips the hook cross-sections are `(θA + wtε(1/4 + wtr·a), i·wtr·b)`,
resp. `(θB - wtε(1/4 + wtr·a), -wtr·b)`, `a² + b² ≤ R²`, lying in the sheet planes). This yields `δ` (collar removed,
outer boundary a longitude on `∂b_R`) and the exact set where the level function must exit the box. It needs the box
level interval of the genuine product-radial stages (not yet fixed in a Lean statement here; DS045 owns the Cantor
gaps). Root may prefer a different split; nothing above depends on it.

## Still not claimed

Homeomorphism of `Ω` with a disk and compactness (DS047); collar removal; local flatness; Cantor values; properties
(1)–(4); any statement about the actual Casson handle or the original theorem.
