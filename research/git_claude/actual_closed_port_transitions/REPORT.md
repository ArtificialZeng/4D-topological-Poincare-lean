# REPORT — CL-ACTUAL-CLOSED-PORT-TRANSITIONS

Contract: integration `5b933549d`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_closed_port_transitions/`.
Commits: ACK `83cdb3b69`, freeze `de404b1f2`, proof `5c0cb5b04`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualClosedPortTransitionsNext.closedPortTransitionsTarget` (sha `db08c5f8`) is PROVED:
`Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `ce75be74`).

`T(sign,k,b) x = localChange (sign k) b x + (FiniteKinkPorts.center (k,b), 0)`, using the canonical involutive switch.
For every `n`, `sign`, `k`:
- **(0)** `T` and `T⁻¹ y = localChange (y − c)` are `ContDiff ℝ ∞` and two-sided inverse. `fderiv T x = localChange`,
  det 1 (`det_localChange`, reused), so the derivative is injective. No transition-success input.
- **(1a)** For every side `b` and EVERY port parameter `p : Torus` (port circle × WHOLE closed normal disk):
  `localInclusion (localPorts (b,p)) = outsideInclusion (outsidePort ⟨(k,b),p⟩)`, and the outside pair is
  `T b (closedRealization (localPorts (b,p)))`.
- **(1b)** For EVERY `q : LocalPatch (sign k)` and `r : Outside n` with
  `localInclusion sign k q = outsideInclusion sign r`, there is a side `b` with `portPair r = T b (closedRealization q)`
  and `dist r.1 (center (k,b)) = portRadius`. There is no strict normal restriction.
- **(2a)** The consumer is MY frozen 19-piece maps (`ad9765a2d`). For every `w` in the whole closed normal disk, some
  local piece contains `(1/2,w)`. For EVERY such piece `j` and every `b`:
  `T b (physicalMap (.inl j) (1/2,w)) = outsideF (1/2,w) ↔ b = true`.
- **(2b)** The same at `t = 0/1`: `T b (physicalMap (.inl j) (0,w)) = outsideF (1,w) ↔ b = false`.

**Side convention.** It was checked against the original definitions before freezing, and the contract's `true` at
`t = 1/2` is correct.
- `localPorts (b,p) = if b then rightOuter else leftOuter`.
- `realization_rightOuter = signedSwap` and `closedRealization_outerSolidTorus = id`.
- `center (k,b) = 4k + (if b then −1 else 1)`, and `center_formula` relates it to `blockCenter`.

The `↔` clauses make the side a theorem, not a premise. No coordinate equality between different charts is assumed;
every equality goes through the actual quotient (`local_clause`/`outside_clause` → `locals_eq_outside_iff`).

## Route

- **(1b)** `locals_eq_outside_iff` gives a port witness `⟨(k',b),p⟩`; `Sigma.mk.inj` gives `k' = k`. Then the (1a)
  realization formulas (rfl) apply, with `localChange_involutive`.
- **`side_unique`.** If both sides carried the same outside pair, then `‖x.1‖, ‖x.2‖ ≤ normalRadius = 1/8`
  (`planeTwist` preserves norm). But same-kink centres are `2` apart, which is a contradiction.
- **(2a/2b)** At the same parameter, my sealed `local_clause` and `outside_clause` give `localInclusion r_loc =
  explicitAttachMap (seamPoint p) = outsideInclusion r_out`.
  - At `t = 0/1`, `seamPoint (0,w) = seamPoint (1,w)` by `AddCircle.coe_period`.
  - (1b) then gives some side. The side is forced by the outside base:
    - `outsideF (1/2,w).1 = blockCenter k + gamma 1 u = 4k − 1 + portRadius·direction(−u)`;
    - `outsideF (1,w).1 = 4k + 1 + …`, by `gamma_one`/`gamma_zero`.

    The wrong centre is at distance `≥ 2 − 1/4`, so it is never on its port circle (`norm_direction`).
  - The `↔` follows from `side_unique`.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ClosedPortTransitionsTarget | -001 exit 0, 0 warnings | db08c5f8 | ec99238a |
| ClosedPortTransitionsRaw | -001 exit 0, 0 warnings | ce75be74 | 75e7035d |
| ClosedPortTransitions | -001 exit 0, 0 warnings | 6ddf5797 | a920651c |
| GateClosedPortTransitions | -001 exit 0, 0 warnings | 1c082546 | bc9577b2 |

- Environment `57853ea7`: own objects, then my sealed `actual_corrected_seam_smooth_pieces` (`ad9765a2d`) and its
  sealed suppliers, then official435.
- `SUPPLIER_PINS.json` pins 16 suppliers with matching receipts. My seam Target and proof match `a3831ab6` and
  `f2b2b899`; root's pieces match `c76c08247`.
- **Gate-001: ALL35** (private 0, generated 6). Every owned declaration has transitive std3 axioms. No owned axiom; no
  unsafe, partial or implementedBy declaration. Closure 43,739; collaring-type names 0.
- **30 USES**: the frozen `portTransition`/`portTransitionInv`/`portPair`; my `piece`, `physicalMap`, `outsideF`,
  `seamPoint`, `firstHalf`, `local_clause` and `outside_clause`; root's `cells_cover`; `localChange`,
  `localChange_involutive`, `det_localChange`, `closedRealization`, `signedSwap`, `localPorts`,
  `locals_eq_outside_iff`, `localInclusion`/`outsideInclusion`, `outsidePort`, `center` and `adjunction_coherence`;
  `center_formula`, `blockCenter`, `gamma_one`/`gamma_zero`, `norm_direction`, `AddCircle.coe_period` and
  `explicitAttachMap`.
- **Imports.**
  - `IMPORTED-SEALED`: my `CorrectedSeamSmoothPieces*` and root's `BoundarySmoothPieces*`.
  - NOT imported: root's seam-rank `actual_corrected_seam_immersion`, the live `actual_finite_concave_collar_ps`
    (substring `Concave`), `BoundaryPiece*`, `InteriorSmooth`, `PositiveStageCollar` and `StageBoundaryLayers`.

Development: 5 probe runs (`PROBE_PROVENANCE.md`). Run 002 had a deliberate `sorry` placeholder, removed in 003.

## Scope

This is closed-port compatibility only. It covers the affine change of chart on the closed ports and its exact
agreement with the frozen seam maps at `t = 1/2` and `t = 0/1`.

NOT claimed:
- the full Stage PS atlas; the concave-corner collar is root's `actual_finite_concave_collar_ps`, not duplicated;
- generator-disk general position, or K4 (`GeneratorDisk.framing`);
- DET or the theorem.

The canonical interior affine atlas, `signedCount` and the K1 cap are consumed or left alone, not repeated. The
original theorem is incomplete. There is no completion percentage.
