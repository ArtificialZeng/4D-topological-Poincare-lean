# Handoff 01 — CL-WHITEHEAD-LONGITUDE-DISK (route 1): original clasp disk, first milestone + local clasp structure

2026-10-19, Claude (Desktop, `agent/claude`). Proof commit **`8633fec3`**; ACK `8f48d140`; branch merged with
integration `ee3ea323` at `671497c7`. Brief: integration `c7f31b58`/`ee3ea323`, root check note
`WHITEHEAD-CAPSULE-CANDIDATE-CHECK.md`. No existing source modified; only the new module was compiled.

## Build and axioms

`research/git_claude/shrinking/WhiteheadSpanningDisk.lean` (681 lines, sha256 `444f2061…85c1a7`, single import
`WhiteheadTube`). Official Lean 4.35.0: exit 0, no errors, no warnings. All 21 terminal declarations:
`[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom`. Receipt and audit:
`research/git_claude/shrinking/whitehead-spanning-disk-build/{RECEIPT-01.md, AxCheckWSD.lean.txt, axioms-run-01.txt}`.

## Exact objects (namespace `Poincare4D.BingShrinking.Whitehead`)

`spanA = -(15/128)`, `spanB = 2π + 15/128`, `spanD = 1/128`, `spanCap t = spanD * √(1 - t²)`;
`spanDomain = {p | |p.2| ≤ 1 ∧ spanA - spanCap p.2 ≤ p.1 ∧ p.1 ≤ spanB + spanCap p.2}` (root's literal Ω);
`spanInner` = the strict inequalities; `spanEdge = spanDomain \ spanInner`;
`spanMap p = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)` (root's literal Δ, with the actual `WI`).

## Proved statements

- `continuous_spanMap : Continuous spanMap`.
- `spanMap_image_subset : spanMap '' spanDomain ⊆ univ ×ˢ closedBall (0 : ℂ) (1/4)`;
  `spanMap_lift_mem_solidTorus : p ∈ spanDomain → |y| ≤ 2 → ((spanMap p).1, y, (spanMap p).2) ∈ solidTorus 2`.
- **Boundary identity** `spanMap_image_spanEdge : spanMap '' spanEdge = Set.range fun u : Real.Angle => tubeChart (u, 0)`,
  from the four original pieces at cross-section 0: `tubeChart_zero_arcI` (`sW4 < σ < sW1` ⇒
  `tubeChart (σ, 0) = spanMap (ΘI σ, 1)`), `tubeChart_zero_arcIII` (`sW2 < σ < sW3` ⇒ `= spanMap (ΘIII σ, -1)`),
  `tubeChart_zero_hookA` (`sW1 ≤ σ ≤ sW2` ⇒ `= spanMap (spanB + spanCap (sin (φA σ)), sin (φA σ))`),
  `tubeChart_zero_hookB` (`sW3 ≤ σ ≤ sW4 + 2π` ⇒ `= spanMap (spanA - spanCap (sin (φB σ)), sin (φB σ))`);
  the selector window `(sW4, sW4 + 2π]` (`sOf`) covers every `u`. No constant or endpoint mismatch: `wtε · 1/4 = spanD`,
  `θB = spanA`, `2π + θA = spanB`, `φA, φB ∈ [-π/2, π/2]` with `cos = √(1 - sin²)`.
- **Exact collision law** `spanMap_eq_iff (hp : p ∈ spanDomain) (hq : q ∈ spanDomain) : spanMap p = spanMap q ↔
  p = q ∨ ∃ r ∈ Icc (-(1/8)) (1/8), (p = (r, 0) ∧ q = (r + 2π, 0)) ∨ (q = (r, 0) ∧ p = (r + 2π, 0))`.
- `spanMap_doubleLocus`: `{x | ∃ p ∈ Ω, ∃ q ∈ Ω, p ≠ q ∧ Δ p = x ∧ Δ q = x} = (r ↦ ((r : Angle), 0)) '' Icc (-(1/8)) (1/8)`.
- Clasp ends: `clasp_lower_end : (-(1/8), 0) ∈ spanEdge ∧ (-(1/8) + 2π, 0) ∈ spanInner`;
  `clasp_upper_end : (1/8, 0) ∈ spanInner ∧ (1/8 + 2π, 0) ∈ spanEdge`;
  `clasp_middle : r ∈ Ioo (-(1/8)) (1/8) → (r, 0) ∈ spanInner ∧ (r + 2π, 0) ∈ spanInner`.
- `injOn_spanEdge : InjOn spanMap spanEdge`; `not_injOn_spanDomain : ¬ InjOn spanMap spanDomain`.
- **Local clasp structure**: `spanMap_image_inter_claspWindow : spanMap '' spanDomain ∩ claspWindow =
  claspSheetLow ∪ claspSheetUp`, where `claspWindow = {x | |x.1.toReal| ≤ 1/4}`,
  `claspSheetLow = (p ↦ ((p.1 : Angle), p.2 · liq)) '' {|p.1| ≤ 1/4 ∧ |p.2| ≤ 1 ∧ spanA - spanCap p.2 ≤ p.1}` (cut off by
  hook B), `claspSheetUp = (p ↦ ((p.1 : Angle), p.2 · lq)) '' {|p.1| ≤ 1/4 ∧ |p.2| ≤ 1 ∧ p.1 ≤ θA + spanCap p.2}` (cut off
  by hook A); `claspSheetLow_subset : ⊆ {x | x.2.re = 0}`, `claspSheetUp_subset : ⊆ {x | x.2.im = 0}`,
  `claspSheetLow_inter_claspSheetUp : claspSheetLow ∩ claspSheetUp = (r ↦ ((r : Angle), 0)) '' Icc (-(1/8)) (1/8)`.

## Not proved / inputs still open (no hidden assumption in any statement)

- `spanInner = interior Ω`, `spanEdge = frontier Ω`, `IsCompact Ω`, `Ω ≃ₜ closed 2-disk`: DS047's generic capsule
  producer (not duplicated). With its frontier formula, `spanMap_image_spanEdge` gives root's `δ '' frontier Ω` form.
- No smoothness of `Δ` (clamped `WI`); no embedded disk; no collar removal, radial height, local flatness, Cantor
  levels or properties (1)–(4). Nothing here is a statement about the actual Casson handle or the original theorem.

## Next (in progress, same exclusive scope)

`WhiteheadSpanningDiskHeight.lean`: the general height-lift injectivity criterion forced by the collision law
(`InjOn (p ↦ ((p.1 : Angle), H p, p.2 · WI p.1)) Ω ↔ ∀ r ∈ [-1/8, 1/8], H (r, 0) ≠ H (r + 2π, 0)`), the formal version
of root's one-sided-height obstruction, and root's explicit two-sided height `ε x (1 - x²)(1 - t²)` as a
nonvacuous instance (edge level fixed, injective lift).
