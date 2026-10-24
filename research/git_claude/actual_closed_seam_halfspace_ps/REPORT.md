# REPORT — CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS

Contract: integration `f9c177a64`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_closed_seam_halfspace_ps/`.
Commits: ACK `063a95d02`, freeze `4dbfa4151`, proof `057141356`, then this report and a separate handoff.

## Result

The frozen target `Poincare4D.ActualClosedSeamHalfspaceNext.closedSeamHalfspaceTarget` (sha `fdd4dca6`) is PROVED:
`Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `0138574b`).

This closes the fourth family of root's finite boundary classification (`every_original_boundary_point`,
`6bbdd0c86`): the original closed ports with normal norm `r`. It uses root's `E`, `H`, `raw`, with `z =
equivRealProdCLM.symm p.2.2`, `w = (r − h) • exp(c + θ)` and
`D = {h < r/2, θ ∈ (−π,π), R − 1/32 < ‖z‖ < R + 1/32}`. Heights are `≥ 0`, including 0.

- **Reuse.** `seamPair c = root physical 0 false c`, by `rfl`.
- **(1)** `D` is open in `H`. `chartPoint c : D → ClosedSource` (ambient `(z,w)`) is an open embedding into my FULL
  closed-normal seam source, which is NOT shrunk and not claimed to be covered at its normal centre.
- **(2)** For every finite `sign`, label `a` and phase `c`, `halfspaceChart = finiteClosedSeamMap ∘ chartPoint` is an
  open embedding into the SAME `FiniteKinkPlumbing.Space sign`, and lies in `FiniteKinkBoundary.boundarySet` iff
  `h = 0`.
- **(3)** EVERY original port `(a,p)` with `‖p.2‖ = r` is hit with `c = arg p.2`, `h = θ = 0`, `z = p.1` and
  `w = p.2`. Its chart value equals both `localInclusion (localPorts (a.2,p))` and `outsideInclusion (outsidePort
  ⟨a,p⟩)`. No chosen-port witness premise is used.
- **(4)** Exact readouts on the WHOLE closed pieces, equality and normal rim included:
  - low piece (`‖z‖ ≤ R`): an actual `q` with `closedRealization q = lowPhysical = if a.2 then signedSwap (sign a.1)
    (z,w) else (z,w)`;
  - high piece (`‖z‖ ≥ R`): an actual `r` with pair `= highPhysical = (center a + z, w)`;
  - both global branches are `ContDiff ℝ ∞`, with injective real derivative at EVERY `d : D`, `h = 0` included.

## Route

- **Chart.** `parameters` (root's homeomorphism pattern on the seam band), then the canonical
  `PlumbingCorner.radialWindow r (r/2) c` (an open embedding), then the product swap, then
  `sourceProduct : band × closedBall 0 r ≃ₜ ClosedSource`. `phaseWindow_coe` matches the formula.
- **Finite and boundary.** `isOpenEmbedding_finiteClosedSeamMap` and `finite_mem_boundary_iff`, with
  `‖w‖ = r − h > 0`.
- **Ports.** The chart point IS `portPoint p` (`Complex.norm_mul_exp_arg_mul_I`), so `finite_port` applies.
- **Readouts.** `finite_low` + `tubeMap_realization`; `finite_high` + `finite_high_coordinates`.
- **Rank.** `lowPhysical = localChange ∘ physical 0 false c` and `highPhysical = physical 0 false c + (center a, 0)`.
  Smoothness is root's `physical_contDiff`. Injectivity is root's GLOBAL `physical_derivative_kernel`, needing only
  `r − h ≠ 0`, through `ContinuousLinearEquiv.comp_fderiv` / `fderiv_add_const`. No polar derivative is re-derived.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ClosedSeamHalfspaceTarget | -001 exit 0, 0 warnings | fdd4dca6 | ab47f05d |
| ClosedSeamHalfspaceRaw | -001 exit 0, 0 warnings | 0138574b | fcfa756c |
| ClosedSeamHalfspace | -001 exit 0, 0 warnings | e41a3b03 | 6f060bb8 |
| GateClosedSeamHalfspace | -001 exit 0, 0 warnings | a3ef1b45 | 787e1cd9 |

- Environment `b633f3f6`: own objects, then my sealed closed-normal seam objects, then root's
  `actual_finite_outside_sheet_ps` environment verbatim.
  - Its canonical directory sequence equals my official435 path.
  - No research directory shadows a canonical module, and there are no differing duplicate module bytes.
- `SUPPLIER_PINS.json`: 38 suppliers. All 33 non-canonical sealed modules have a matching receipt. Receipt sources
  equal `6bbdd0c86` (`OutsideSheetTarget`, `OutsideSheetRank`) and `977e69632` (`ClosedNormalSeam`).
- **Gate-001: ALL67** (private 0, generated 28). Every owned declaration has transitive std3 axioms. No owned axiom;
  no unsafe, partial or implementedBy declaration. Closure 31,356; collaring-type names 0.
- **33 USES**, including:
  - my `finiteClosedSeamMap`, its open embedding, boundary, port, low/high laws;
  - root's `raw`/`physical`/`physical_contDiff`/`physical_derivative_kernel`;
  - the canonical `radialWindow` and its open embedding, `phaseWindow_coe`, `tubeMap_realization` and `localChange`.
- **Imports.**
  - Root's `OutsideSheetTarget` imports `FiniteOuterCornerMain`, which TRANSITIVELY imports root's sealed
    seam-immersion chain and my earlier sealed scopes.
  - The gate therefore enforces an exact 33-module whitelist. Probe 007 found that my first exclusion draft was
    wrong; the failing run is kept.
  - Root's concave scopes, `FiniteBoundaryRegularCover`/`OutsideSheetMain`, my `ClosedPortTransitions`, the interior
    atlas, collar and boundary layers are NOT imported.

Development: 8 probe runs, failures kept (`PROBE_PROVENANCE.md`).

## Scope and remaining

These are literal smooth full-rank physical BRANCHES. Global differentiability of the quotient is not claimed. Still
separate: full Stage PS transitions, prescribed framing (K4), DET, infinite Casson, the theorem. The original
theorem is incomplete. There is no completion percentage.
