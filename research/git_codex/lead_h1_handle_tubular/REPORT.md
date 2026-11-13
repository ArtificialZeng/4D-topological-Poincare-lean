# LEAD-CX-H1-HA0B — final worker report

Status: **CONDITIONAL REDUCTION; HA0b GEOMETRY OPEN**. The original
`poincare_4d_topological` remains INCOMPLETE. No independent review is claimed.

## Exact result

Namespace `Poincare4D.H1.Handle`, with the same ambient parameters as the frozen
R2.1 target:

```lean
handleTubularTarget_holds :
  ht_singleSiteTubularTarget U → handleTubularTarget U
handleTubularTarget_of_oneCore :
  ht_oneCoreTubularTarget U → handleTubularTarget U
handleTubularTarget_iff_oneCore :
  handleTubularTarget U ↔ ht_oneCoreTubularTarget U
```

These are CONDITIONAL terminals and an unconditional equivalence. There is NO
unconditional theorem `handleTubularTarget U`. The equivalence makes explicit
that the central one-core geometry is still necessary and has not been proved
by repackaging it. The collars are supplied as the frozen target's `C` argument;
no proof of HA0a is claimed.

The precise residual is in `source/HTCollar.lean`, definition
`ht_oneCoreTubularTarget`: for one actual `HandleSiteR2 X N .attach`, a support
`V`, and a supplied `CollarData X N (fun _ : Fin 1 => S) V`, produce
`Nonempty (HTLocalTube S V)`. `HTLocalTube` explicitly requires a smooth tube,
open model-open image, smooth inverse, left inverse on the entire model region,
exact core, face and off-face placement, support containment and adapted normal
slices on the attaching sphere. It omits injectivity, which is derived.

## What is actually proved

* `HTCompact` (73 lines): continuity of the face coordinate; compactness of all
  core domains and actual disks; disjoint open neighborhoods of any finite
  disjoint compact family in a Hausdorff space, inside a specified open set;
  specialization to the actual cores inside `C.G`.
* `HTLocal` (67): exact residual data and open supplier definition; injectivity
  and right inverse derived from the left inverse.
* `HTMain` (57): all frozen fields assembled from individual tubes; pairwise
  disjoint images and containment in `C.G` proved; conditional frozen terminal;
  unconditional empty-batch conclusion.
* `HTCollar` (80): restrict all given flows literally to `C.G ∩ V` for one
  site. Compact closure, smoothness, level, stratum, off-boundary and injectivity
  fields are inherited by proved restrictions. This removes all other batch
  sites from the remaining geometric supplier.
* `HTProjection` (87): actual map `w ↦ C.fflow (w, N.c - N.ρ w)` is smooth on
  the supplied frontier band, maps to `frontier X`, preserves both sides and
  fixes the actual attaching core. This is boundary correction data only; it
  does not supply the full rank or inverse of an ambient tubular map.
* `HTEquivalence` (50): extract an actual single tube from frozen `TubeData`
  and prove the converse reduction, hence exact singleton equivalence.
* `HTAudit` (96): throwing exact conditional-type/equivalence checks and
  all-owned safety plus transitive-axiom audit.

Every module is below 400 lines. The final source and receipt snapshot/log
hashes were checked. The only successful-build diagnostics outside the audit
are unused-section-variable linter warnings.

## Official Lean 4.35.0 evidence

All commands are `python3 environment/build.py <Module>` in this scope. Only
these official `build/*.json` receipts are evidence; probes are exploratory.

| Module | Receipt | Exit |
|---|---|---|
| HTCompact | build/HTCompact-001.json | 1 |
| HTCompact | build/HTCompact-002.json | 0 |
| HTLocal | build/HTLocal-001.json | 0 |
| HTMain | build/HTMain-001.json | 0 |
| HTCollar | build/HTCollar-001.json | 0 |
| HTAudit, initial four modules | build/HTAudit-001.json | 0 |
| HTProjection | build/HTProjection-001.json | 0 |
| HTEquivalence | build/HTEquivalence-001.json | 0 |
| HTAudit, final six modules | build/HTAudit-002.json | 0 |

The first compact build failed on missing explicit coordinate-projection type
arguments and was repaired. This is the only failed official attempt (1 strike
for HTCompact; none for the others). No watchdog kills. Final audit:

```text
EXACT_CONDITIONAL_FROZEN_HA0B_TYPES_AND_EQUIVALENCE PASS
CLOSURE_CONSTANTS 34729; ROOTS 85
AXIOMS #[Quot.sound, Classical.choice, propext]
ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS
```

The 85 roots include generated structure declarations, not 85 independent
geometric theorems. The audit does not prove the residual hypothesis.

## Open construction and reuse diagnosis

The normal-bundle/trivialization, full-rank global thickening and smooth inverse
for a disk in the actual five-dimensional `W U` are not constructed. The
boundary/half and mixed-corner cases, global core preservation, and extension
and reparameterization to the fixed radius-40 model remain part of that task.
The frontier projection proves one useful ingredient; its ambient rank is not
that of a tube. A full adapted tube needs a rank-preserving relative correction.

Read-only reuse checks found no direct supplier:

* `actual_original_neat_tube`, `neat_tube_ambient_chart`, and
  `normal_tube_parallel_transversality` consume existing tubes/ambient charts.
* `regular_embedded_arc_tube`/`WholeManifoldArc` concern a four-dimensional
  ambient manifold with a three-dimensional normal section, not this general
  five-dimensional disk/half/corner target.
* `actual_normal_quotient_bundle` and `actual_smooth_normal_frame_approximation`
  construct bundle/frame data for a complex-plane immersion in a four-dimensional
  half-space manifold. Their hypotheses and normal rank do not match the
  actual five-dimensional `W U`; no dimension-changing adapter was assumed.
* `WhiteheadSpanningDiskTube` computes intersections with a specific explicit
  clasp tube, not a tubular-neighborhood existence theorem for these cores.

The proposed full construction and field suppliers are in `PLAN.md`. The worker
stops with the precise geometric gap recorded, without claiming the conjectural
construction has been implemented.

## Scope

Only this assigned directory was written. No network, sub-agents, Git state
changes, installs, configuration/toolchain changes, environment edits, frozen
source edits or dependency rebuilds. No added mathematical axioms or prohibited
proof commands. Leadership and allocation remain with Claude.
