# REPORT — CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION

Contract: integration `14ddde77c`, `coord/lead/tasks/CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_positive_seam_reconstruction/`.
Commits: ACK `bc11e23d7`, freeze `3f9f93e76`, proof `71a2a46e9`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualPositiveSeamReconstructionNext.positiveSeamReconstructionTarget` (sha `a29a97c0`)
is PROVED: `Poincare4D.ActualPositiveSeamReconstructionProof.positiveSeamReconstructionTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `d7a6dc50`).

There are no new definitions. `radialMark` and every parameter shape (`n`/`sign`/`count`/`W`/`R`/`hscope`/`hr`/`hRW`)
are imported from my committed `ParametricPortSeamTarget` (`87a3d7ada`).

The four clauses, all parameters quantified (`n = 0`, `c = 0` and all signs included):

1. **Parent** (`parent_reconstruct`). Assume `t ≠ 0` and `globalRay sign W R hscope hr hRW (b,t) = explicitAttachMap
   sign count k a`. Then some `c ∈ torusBoundary (count k)` has `b.val.val = explicitAttachMap sign count k c` and
   `a = radialMark t c`.
2. **Child, block ray** (`child_block_reconstruct`). Assume `t ≠ 0` and `blockRay sign (b,t) = correctedMark sign a`.
   Then some `u ∈ torusBoundary c` has `b.val = correctedMark sign u` and `a = radialMark t u`.
3. **Child, global ray** (`child_global_reconstruct`). The same as 2 with `b : Cut sign`, `globalRay` and `b.val.val`,
   for every admissible `W`/`R`/`hscope`/`hr`/`hRW`.
4. **Clock uniqueness** (`clock_unique`). For `u`, `v` on the rim and `s`, `t ≠ 0`:
   `radialMark s u = radialMark t v → s = t ∧ u = v`.

The only hypotheses are the actual point equalities and `t ≠ 0`. The proof produces internally the normalized base, the
nonzero normal, the clock equality and the exclusion of zero normals.

**Specification check.** All four clauses hold as frozen, so no change is proposed. Clause 4's hypothesis `s ≠ 0` is
REDUNDANT, because `s = t` is derived and only `t ≠ 0` is used. The frozen statement keeps it as the contract gives it;
this weakens nothing.

## Route

- **Normalization**, for `a` with nonzero normal:
  - `clock a = ‖a.2‖/normalRadius`, which is nonzero;
  - `rimBase a = (a.1, (normalRadius/‖a.2‖) • a.2)`, which lies on the rim;
  - `radialMark (clock a) (rimBase a) = a`.
- **Nonzero normal.**
  - My FORWARD formula (`29618909f`: `parent_seam`/`child_block_seam`/`child_global_seam`) at `(rimBase a, clock a)`
    gives `b'` with the same ray value at time `clock a`.
  - Actual positive-time injectivity then gives `b = b'` and `t = clock a`:
    - root's `globalRay_injOn_positive` (sealed `GlobalPortCylinder`, `1ffbb2aa8`/`fa183027d`);
    - or the block MC's `positiveRay_injective` through `blockRay_positive`.
- **Zero normal** (impossible). The hit point is an actual spine point, derived from the actual marks:
  - `correctedMark (z,0)` lies on the core boundary circle, inside the core (`coreBoundary_subset_core`);
  - `explicitAttachMap (z,0)` is the tube's zero-normal circle, because `center = 0` and the normal is
    `(r/normalRadius) • 0`; this is the port ray at time `1` in `allPortSpine`.

  This contradicts root's `globalRay_time_zero_of_core` or the block `positiveRay_away` at `t ≠ 0`.
- **Clause 4.** Normal norms give `s·normalRadius = t·normalRadius`, so `s = t`; then `smul_right_injective` with
  `t ≠ 0`.

No replacement marking, abstract MC, presumed saturation, reconstruction or success input. The forward formulas are
consumed, not redone.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| PositiveSeamReconstructionTarget | -001 exit 0, 0 warnings | a29a97c0 | 41f4dd74 |
| PositiveSeamReconstructionRaw | -001 exit 0, 0 warnings | d7a6dc50 | 480ac1b4 |
| PositiveSeamReconstruction | -001 exit 0, 0 warnings | ed6cc5d3 | be37c5ee |
| GatePositiveSeamReconstruction | -001 exit 0, 0 warnings | 961e50ac | 3badf2f6 |

- Environment sha `e6079725…`: own objects, then my sealed `actual_parametric_port_seam` objects, then root's COMMITTED
  `fa183027d` MC environment verbatim. Root's committed sources are unchanged from `fa183027d` to HEAD `eb6e6bf0f`.
- `SUPPLIER_PINS.json` pins 15 supplier objects. Each research-scope supplier object matches the olean sha of a
  committed build receipt, among them root's `GlobalPortCylinder-002`, `GlobalPortRayPositive-003`,
  `KinkyBlockCylinderInjection-002`, `ReembeddingCoreConsistency-002` and `MultiportBlockTarget-001` (all in
  `fa183027d`) and my `ParametricPortSeam-001`.

Gate results:
- **ALL20** (private 0, generated 2): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 43,350 constants.
- **USES**: `radialMark`, `parent_seam`, `child_block_seam`, `child_global_seam`, `globalRay`,
  `globalRay_injOn_positive`, `globalRay_time_zero_of_core`, `blockRay`, `blockRay_positive`, `positiveRay_injective`,
  `positiveRay_away`, `coreBoundary_subset_core`, `allPortSpine`, `center`, `explicitAttachMap`, `correctedMark`,
  `torusBoundary`.
- The gate THROWS on any imported module named `StageRay*`. Root's 7 current uncommitted drafts (`StageRayCover`,
  `StageRayNegative`, `StageRayOverlap`, `StageRayPasting`, `StageRayPieces`, `StageRaySeam`, `StageRaySpine`) are not
  imported.
- Collaring-type names: 0 in the producer closure, the frozen target and owned direct references.

Development: 5 probe runs, all archived (see `PROBE_PROVENANCE.md`).

## Remaining assembly and OPEN gaps

- **Next (root).** Full finite-Stage positive-time injectivity:
  - the actual quotient intersection gives one seam parameter;
  - clauses 1–3 recover both boundary bases with the same time;
  - clause 4 synchronizes the two clocks.

  Then the full finite Stage MC (`finiteStageMappingCylinderTarget`, freeze `1f97ff261`).
- **OPEN.** Prescribed framing/smooth Kirby structure, Lemmas 4.3–5.1, infinite Casson, Whitney/DET and the product.

The original theorem is incomplete. There is no completion percentage.
