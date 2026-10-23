# REPORT — CL-ACTUAL-PARAMETRIC-PORT-SEAM

Contract: integration `9293b2ae5`, `coord/lead/tasks/CL-ACTUAL-PARAMETRIC-PORT-SEAM/TASK.md`. Author: Claude-Q, branch
`agent/claude-q`, exclusive scope `research/git_claude/actual_parametric_port_seam/`.
Commits: ACK `0bc222b8d`, freeze `87a3d7ada`, proof `29618909f`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualParametricPortSeamNext.parametricPortSeamTarget` (sha `bb62904c`) is PROVED:
`Poincare4D.ActualParametricPortSeamProof.parametricPortSeamTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `ca238b92`).

The only new definition is `radialMark t a := (a.1, normalContraction (unitInterval.symm t) a.2)`, the contract's
literal formula. The proof's `radialMark_normal` shows its normal is `t • a.2`. Everything else is unchanged: `Block`,
`Cut`, `blockRay`, `globalRay`, `explicitAttachMap`, `correctedMark` and `torusBoundary`.

The three exact conclusions, every quantifier kept (`n = 0` and all signs included):

1. **Parent** (`parent_seam`). For every `sign : Fin n → Bool`, `count`, `k`, admissible `W`, `R` with root's exact
   `hscope`/`hr`/`hRW`, and `a ∈ torusBoundary (count k)`, some `b : Cut sign` has
   - `b.val.val = explicitAttachMap sign count k a`, and
   - for all `t`: `globalRay sign W R hscope hr hRW (b,t) = explicitAttachMap sign count k (radialMark t a)`.
2. **Child, block ray** (`child_block_seam`). For every `sign : Fin c → Bool` and `a ∈ torusBoundary c`, some
   `b : PositiveBoundary sign` has
   - `b.val = correctedMark sign a`, and
   - for all `t`: `blockRay sign (b,t) = correctedMark sign (radialMark t a)`.
3. **Child, global ray** (`child_global_seam`). The same as 2 with `b : Cut sign` and `globalRay`, for every admissible
   child `W`, `R`, `hscope`, `hr`, `hRW`.

Every subtype membership (`Cut`, `PositiveBoundary`) is PRODUCED in the proof. Since `Cut ⊆ PositiveBoundary ⊆ Block`
are subtypes, each `b` is determined by its block value.

None of the contract's formulas turned out false, so no change is proposed.

## Route

- **Parent.**
  - `explicitAttachMap = tube ∘ torusCoordinates`, whose normal part is definitionally `(r_k/normalRadius) • a.2`
    (`torusCoordinates_normal`, `rfl`). On `torusBoundary` this has norm exactly `r_k`.
  - `q := r_k⁻¹ • (normal)` is a unit direction (`seamDirection`).
  - The base point is root's `annularBase k (z,(q,0))`, the inner edge `u = 0` of my annulus.
    - Its block value is the SAME explicit tube point (`annularBase_val`): my `annulusHomeomorph_apply`, root's
      `widePositiveChart_restrict`, and `annRadius 0 = r_k`.
  - The ray: root's `globalRay_param`, then `portRay_inner` (`tube k (z, (r_k t) • q)`).
    - `(r_k t) • q = t • (normal) = (r_k/normalRadius) • (t • a.2)`, which is `torusCoordinates (radialMark t a)`; the
      base `z` is unchanged.
- **Child, block ray.**
  - Membership: the original block corner `actualKinkyCornerTarget_holds`
    (`positiveBoundary ∩ negativeFace = correctedMark '' torusBoundary`).
  - The ray: `blockRay (b,t) = homotopyFun (symm t, outerMark (markingTwist a))`, then the canonical
    `homotopyFun_outerMark` and root's `markingTwist_contraction` (`50123c16d`, all parameters).
- **Child, global ray.**
  - A rim point is in `negativeFace`, so it is exterior (my `negative_mem_exterior`, `260f2fa89`) and in `cut`
    (`cut_eq`, `f8e988d4f`).
  - Root's `globalRay_exterior` reduces the global ray to the block ray of 2.

There is no seam-compatibility, marking-equality, MC, embedding or Stage input. This scope does not build the Stage
global pasting.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ParametricPortSeamTarget | -001 exit 0, 0 warnings | bb62904c | c9443d39 |
| ParametricPortSeamRaw | -001 exit 0, 0 warnings | ca238b92 | c561b61a |
| ParametricPortSeam | -001 exit 0, 0 warnings | 52bc0247 | c483e4b6 |
| GateParametricPortSeam | -001 exit 0, 0 warnings | 887e224b | c153bf96 |

- Environment sha `3acbb3b6…`: own objects FIRST, then root's COMMITTED `actual_finite_stage_mapping_cylinder`
  environment at `fa183027d` verbatim (41 entries). Root's working copy is modified and uncommitted.
- `SUPPLIER_PINS.json` pins 15 supplier objects. Every research-scope supplier object matches the olean sha of a
  committed build receipt, including root's `GlobalPortRayGlue-003`, `GlobalPortRayAnnulus-002`,
  `OriginalPortRayBoundary-003`, `FiberedCollapseMark-002` and `FiberedCollapseCore-003`, all present in `fa183027d`.

Gate results:
- **ALL15** (private 0, generated 2): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 42,842 constants.
- **USES**: `radialMark`, `globalRay`, `annularBase`, `globalRay_param`, `globalRay_exterior`, `portRay_inner`,
  `widePositiveChart_restrict`, `annulusHomeomorph_apply`, `explicitAttachMap`, `correctedMark`, `torusBoundary`,
  `blockRay`, `actualKinkyCornerTarget_holds`, `homotopyFun_outerMark`, `markingTwist_contraction`,
  `negative_mem_exterior`, `cut_eq`.
- Root's uncommitted drafts `StageRayOverlap`, `StageRayPasting`, `StageRayPieces` and `StageRaySpine` are NOT
  imported.
- Collaring-type names: 0 in the producer closure, the frozen target and owned direct references.

Development: 6 probe runs, all archived (see `PROBE_PROVENANCE.md`). Run 005 was an unchanged re-run caused by a shell
quoting slip and is recorded as such.

## Remaining all-height assembly and OPEN gaps

- **Next (root).** Turn these pointwise formulas into Stage equality on each whole attaching rim via
  `complete_corrected_seam`; then the global finite Stage ray pasting over my block cover (`356d37626`) and
  `finiteStageMappingCylinderTarget` (freeze `1f97ff261`). Neither is built here.
- **OPEN.** The full finite Stage MC, smooth/Kirby structure, Lemmas 4.3–5.1, infinite Casson, Whitney/DET and the
  product.

The original theorem is incomplete. There is no completion percentage.
