# Compile and axiom receipt 102 — CP2.9: source separation of the four pieces

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2 (`CP2-GLUING-DESIGN.md`, source separation). Builds on:
  - receipt 53 (`slabMap_not_tube`, `boundaryAction_page_eq`);
  - receipt 60 (`colH`, `floorAt`, `ceilAt`);
  - receipt 94 (`outerRegion`);
  - receipts 96 and 99 (`lowerS`).

  Read-only library consumers: `adjunctionCell_eq_lower_iff`, `surfaceSet_eq_union`, `outsideCondition`,
  `disjoint_outerMark_localInclusion`, `parentAction_outside`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiSourceSep.lean`, 512 lines, sha256
  `016c5d12dbeebf63af2ada23986f9c7429b030f1649b4a628af909ec10aad625`.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0, empty log (`compile-psi-e3r-SourceSep.txt`).
- Owned audit (`AuditSourceSep.lean.txt`): `AUDIT-SOURCESEP owned declarations=18 nonstandard=0`
  (`audit-psi-e3r.txt`). `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for:
  - `coface_eq_lowerS`, `outer_eq_lowerS`, `page_outer`;
  - `slabMap_tube_closed`, `windowCol_tube_closed`;
  - `slab_eq_window`, `coface_window_longitude`.
- Controls (`ControlPsi-e3r.lean.txt`, `control-psi-e3r.txt`; exit 1). All three fail semantically:
  1. A window column point in the closed small tube is claimed always to be a column bottom. On the ceiling shadow it
     is a top (`t = 1`).
  2. A slab point that is a window column point is claimed always to be on the floor slab. It may be on the ceiling
     slab, and `1/4 ≠ 2π - 1/4`.
  3. A coface point that is a window column point is claimed to have transverse norm `1`. It is on the edge
     `‖z‖ = 2`.

## Proved

- **`coface_eq_lowerS`**: if `smallSourceCoface a = lower P`, then `‖a.2‖ = 2` and
  `P = tubeAt (loopOf a.2) (ρ e^{i a.1})`. The proof uses `adjunctionCell_eq_lower_iff` and the handle attaching
  map.
- **`outer_eq_lowerS`**: if `smallSourceOuter a = lower P`, then `P` is in the outer region.
- **`flow_mem_outer`**: the outer region is invariant under the phase flow.
- **`page_outer`**: a page point in the outer region is an outer page point `outerPage x` with `‖x‖ = 8`. Such a
  point is not local, by `disjoint_outerMark_localInclusion`. So it is on the outside surface graph
  `v = nr · surfacePhase q`.
- **`slabMap_tube_closed`**: a slab point over a kept page point that lies in the CLOSED small tube
  (`‖w‖ ≤ ρ`) is over a band edge `pageChart (z, ±ρ)`. The proof is the closed-tube refinement of
  `slabMap_not_tube`, with `eR² + hR² = ρ²` and strict monotonicity of the stretch.
- **`windowCol_tube_closed`**: a window column point in the closed small tube is on the tube circle `‖w‖ = ρ`. It
  is either
  - a column bottom (`t = 0`, `Im w ≥ 0`, `Re w ∈ [eL θF, eR θF]`), or
  - a column top (`t = 1`, `Im w ≤ 0`, `Re w ∈ [eL θC, eR θC]`).

  The proof uses the return law on the same page or the next page, `floorH ≥ √(ρ² - x²)`, `ceilH ≤ -√(ρ² - x²)`,
  and the signs `hR, hL > 0` at `θF` and `< 0` at `θC`.
- **`slab_eq_window`**: a slab point that is a window column point is either `θ = θF` at a column bottom or
  `θ = θC` at a column top. The proof uses the return law, `pageHgt ≤ floorAt`, `ceilAt ≤ pageHgt` and strict
  monotonicity in the level.
- **`coface_window_longitude`**: a small coface point that is a window column point is on the edge `‖z‖ = 2`. Its
  longitude is in the floor band range `[vR θF, π - vL θF]` or in the ceiling band range `[π - vL θC, 2π + vR θC]`,
  via strict antitonicity of `cos` on `[0, π]`.

## Not claimed

None of the following is proved here:
- the target side of the separation;
- injectivity of `χ`, `χ` landing on the small boundary;
- ψ and CP3;
- `FullProductExists` (Codex's scope, still OPEN).
