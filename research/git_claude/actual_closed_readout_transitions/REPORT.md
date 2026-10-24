# REPORT — CL-ACTUAL-CLOSED-READOUT-TRANSITIONS

Contract: integration `b5f0bd04d`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_closed_readout_transitions/`.
Commits: ACK `0064cadc7`, freeze `bf94d26f3`, proof `769544b3d`, then this report and a separate handoff.

## Result

The frozen target `Poincare4D.ActualClosedReadoutTransitionsNext.closedReadoutTransitionsTarget` (sha `ba03ee0a`) is
PROVED: `Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `efb341d3`).

The finite index is `Option (Label n × Bool)`:
- `none` ↦ `id`;
- `some ((k,b),false)` ↦ my original `portTransition sign k b`;
- `some ((k,b),true)` ↦ my original `portTransitionInv sign k b`.

The second Bool is the direction. `flip` negates it and fixes `none`.

- **(1)** `Finite (Index n)`. Every change is `ContDiff ℝ ∞` and injective, with injective `fderiv` at EVERY point.
  `flip` is an involution, and `change (flip i)` is a two-sided inverse of `change i`.
- **(2)** For EVERY `n`, `sign`, `x`, `v`, `w`: if `v` and `w` are both `PhysicalReadout`s of `x` (root's frozen
  definition, `b121dbdd4`), then `∃ i, w = change sign i v`. This covers original closed points, ports and the
  normal rim. There is no strict-interior or transition-success premise.
- **(3)** For ANY topological `S` (universe-polymorphic), any `x : S → Space sign`, and continuous `f`, `g` with
  readouts at every parameter: each `{s | g s = change i (f s)}` is closed, and their union is `univ`. These are the
  closed refinement sets for root's analytic inverse lemma. Global smoothness across seams is NOT claimed.

## Route

- **Changes.**
  - Reused from `5c0cb5b04`: `contDiff_portTransition`/`Inv`, `portTransition_leftInverse`/`rightInverse` and
    `injective_fderiv_portTransition`.
  - Proved here, since it was not supplied before: `hasFDerivAt_portTransitionInv`, the inverse's derivative, equal
    to the same canonical switch `localChange`.
- **Relation**, by cases on the two readouts:
  - local/local: `isClosedEmbedding_localsInclusion` and `Sigma.mk.inj` give the SAME kink and the SAME patch point,
    hence `id`; different kinks cannot be equal;
  - outside/outside: `isClosedEmbedding_outsideInclusion`, hence `id`;
  - local/outside: my `equality_clause`, which holds for EVERY actual equality, closed normal rim included; this
    gives `portTransition`;
  - outside/local: the same clause and the left inverse give `portTransitionInv`.

  The port geometry is not re-proved.
- **Refinement.** `isClosed_eq` with the continuity of the changes; the union is `univ` by the relation.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ClosedReadoutTransitionsTarget | -001 exit 0, 0 warnings | ba03ee0a | 7d11a2dc |
| ClosedReadoutTransitionsRaw | -001 exit 0, 0 warnings | efb341d3 | 0333720f |
| ClosedReadoutTransitions | -001 exit 0, 0 warnings | 3acbb0f8 | c49417c0 |
| GateClosedReadoutTransitions | -001 exit 0, 0 warnings | d9be1844 | b96c297d |

- Environment `cc11edd9`: own objects, then my sealed closed-port objects, then root's
  `actual_finite_regular_boundary_atlas` environment verbatim.
  - Its canonical sequence equals my official435 path.
  - My sealed modules resolve to identical oleans, and there are no differing duplicate module bytes.
- Root's `RegularBoundaryTarget` receipt source `7c2e24d8` equals `b121dbdd4`.
- `SUPPLIER_PINS.json`: 53 suppliers; all 51 non-canonical sealed modules have a matching receipt.
- **Gate-001: ALL19** (private 0, generated 2). Every owned declaration has transitive std3 axioms. No owned axiom;
  no unsafe, partial or implementedBy declaration. Closure 27,933; collaring-type names 0.
- **15 USES**: `change`, `flip`, `PhysicalReadout`, my `portTransition`/`Inv`, `equality_clause` and the affine laws,
  `isClosedEmbedding_localsInclusion`/`outsideInclusion`, `localChange` and `isClosed_eq`.
- **Imports.** Root's frozen Target transitively imports root's sealed boundary-inverse, outside-sheet, concave and
  seam chains. The gate enforces the exact 51-module whitelist. Root's exclusive proof assembly
  (`RegularBoundaryMain`, …) is NOT imported.
- Development: 4 probe runs, all passing (`PROBE_PROVENANCE.md`).

## Scope

This is only the closed geometric relation and its closed refinement. Root owns the analytic chart-overlap assembly
(`0790df73e`, not imported). NOT claimed: global smoothness across seams, Stage PS, K4, DET, infinite Casson, the
theorem. The original theorem is incomplete. There is no completion percentage.
