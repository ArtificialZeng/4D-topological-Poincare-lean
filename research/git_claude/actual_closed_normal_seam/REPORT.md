# REPORT — CL-ACTUAL-CLOSED-NORMAL-SEAM

Contract: integration `ac13fb95e`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_closed_normal_seam/`.
Commits: ACK `32189b792`, freeze `46c9e9999`, proof `977e69632`, then the separate handoff.

## Result

The frozen target `Poincare4D.ActualClosedNormalSeamNext.closedNormalSeamTarget` (sha `5a3435fd`) is PROVED:
`Poincare4D.ActualClosedNormalSeamProof.closedNormalSeamTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `99a18df8`).

The source is `S = {R − 1/32 < ‖z‖ < R + 1/32, ‖w‖ ≤ r}`, with `R = portRadius = 1/4`, `r = normalRadius = 1/8` and
the canonical `GlobalPlumbingSeam.width = 1/32`. It includes the WHOLE closed normal disk; no disk is shrunk and the
base interval is unchanged.

- **(0) Source.** `S` is the open base band ∩ `{‖w‖ ≤ r}`, and `¬ IsOpen S`: the normal rim is genuinely included.
- **(1) One original kink, every sign and port side `b`.** `closedSeamMap` is defined as the canonical
  `localInclusion (tubeMap negative b (z,w))` for `‖z‖ ≤ R` and `outsideInclusion (center b + z, w)` for `‖z‖ ≥ R`.
  It is:
  - continuous and injective, and an `IsOpenEmbedding` for the inherited topology;
  - given by literal formulas on the whole closed low and high pieces;
  - in the original `boundarySet` iff `‖w‖ = r`;
  - equal, at EVERY port `(z,w) : Torus`, to `localInclusion (localPorts (b,(z,w)))` and to
    `outsideInclusion (outsidePort b (z,w))`;
  - equal to the canonical strict `GlobalPlumbingSeam.seamMap` and the 3D `GlobalPlumbingBoundarySeam.seamMap` /
    `boundarySeamMap` on their sources, which lie inside `S`.
- **(2) Every finite sign and label `a = (k,b)`.**
  - `closedLift` goes into the SAME `FiniteKinkGeneratorTubes.CommonSpace`. It is an `IsOpenEmbedding` with
    `oldMap ∘ closedLift = ⟨k, closedSeamMap⟩`.
  - The literal `finiteClosedSeamMap = actualMap ∘ closedLift`, also an `IsOpenEmbedding`.
  - Its low representative is `localInclusion sign k (tubeMap …)`. Its high representative is
    `outsideInclusion sign (translatedOutside k …)`, with coordinates `(center a + z, w)`.
  - It is in `FiniteKinkBoundary.boundarySet` iff `‖w‖ = r`.
  - It covers every finite closed port, via both `localInclusion (localPorts …)` and
    `outsideInclusion (outsidePort ⟨a,p⟩)`.

## The new openness proof

The strict `isOpen_source`/`isOpenEmbedding_seamMap` are NOT used; the gate asserts their absence.
- For `V` open in `S`, `isOpen_induced_iff` gives `V = S ∩ W` with `W` ambient-open.
- In both adjunction pieces the preimage of `F '' V` is a coordinate preimage of `S ∩ W` (coordinate recovery and
  reconstruction, re-proved on `S`).
- **Local side** (`localCoords_second_le`). The closed patch is the cross set {`‖·.1‖ ≤ R ∧ ‖·.2‖ ≤ r`} ∪
  {`‖·.1‖ ≤ r ∧ ‖·.2‖ ≤ R`}. Near the seam the base exceeds `7/32 > r`, which forces the other coordinate `≤ r`.
- **Outside side.** The normal coordinate always lies in `closedBall r`.
- Hence `S` may be replaced by the OPEN band, both preimages are open, and the adjunction quotient criterion gives
  `IsOpenMap`.

Finite boundary needed no extra bridge. The literal finite representatives meet `FiniteKinkBoundary.localInclusion_mem_iff`
/ `outsideInclusion_mem_iff` directly (base `< outerRadius n`).

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ClosedNormalSeamTarget | -001 exit 0, 0 warnings | 5a3435fd | e41eea1c |
| ClosedNormalSeamRaw | -001 exit 0, 0 warnings | 99a18df8 | d72010ae |
| ClosedNormalSeam | -001 exit 0, 0 warnings | 710f6c65 | 7d3f69de |
| GateClosedNormalSeam | -001 exit 0, 0 warnings | 558fa143 | 16c7d469 |

- Environment `07847c35`: own objects, then the official435 path, verbatim as in my earlier scopes.
  `SUPPLIER_PINS.json` pins 14 canonical oleans.
- **Gate-001: ALL106** (private 0, generated 19). Every owned declaration has transitive std3 axioms. No owned axiom;
  no unsafe, partial or implementedBy declaration. Closure 17,330; collaring-type names 0.
- 47 USES. Among them:
  - the frozen maps;
  - the canonical `tubeMap` (with `tubeMap_realization` and `tubeMap_eq_port`);
  - the strict and boundary `seamMap`s;
  - both boundary predicates and their `mem_iff`;
  - `commonRangeHomeomorph`, `oldMap`/`actualMap` and their open embeddings, `oldMap_local`/`_outside`,
    `local_mem_oldMap`/`outside_mem_oldMap`, `translatedOutside`, `translation_hole`;
  - `adjunction_cell_eq_lower_iff`, `isQuotientMap_adjunctionMk`, `adjunction_coherence`, `isOpen_induced_iff`.
- NOT imported: root's concave scopes, seam rank, `BoundaryPiece*`, interior atlas, collar, boundary layers; my other
  scopes.
- Development: 7 probe runs; failures 001 and 005 were fixed (`PROBE_PROVENANCE.md`).

## Scope

These are the closed-normal seam boundary charts only. Root's `actual_concave_collar_coverage` covers the other
sheets and is not duplicated. NOT claimed: the full Stage PS atlas, framing (K4), DET, infinite Casson, the theorem.
The original theorem is incomplete. There is no completion percentage.
