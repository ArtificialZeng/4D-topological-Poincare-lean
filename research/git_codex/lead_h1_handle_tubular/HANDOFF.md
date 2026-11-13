# LEAD-CX-H1-HA0B — final handoff

Status: **CONDITIONAL; BLOCKED ON ONE-CORE GEOMETRIC EXISTENCE**. Stopping with
all implemented modules officially built and audited. Original Poincare theorem
INCOMPLETE; frozen HA0b is NOT proved unconditionally.

## Exact delivered terminals

In namespace `Poincare4D.H1.Handle`:

```lean
handleTubularTarget_of_oneCore :
  ht_oneCoreTubularTarget U → handleTubularTarget U
handleTubularTarget_holds :
  ht_singleSiteTubularTarget U → handleTubularTarget U
handleTubularTarget_iff_oneCore :
  handleTubularTarget U ↔ ht_oneCoreTubularTarget U
```

The open `ht_oneCoreTubularTarget` is defined in `source/HTCollar.lean`.
For one actual attaching site `S`, support `V`, and supplied singleton collar,
it asks for `HTLocalTube S V` (record in `source/HTLocal.lean`). That record
retains every geometric requirement of the frozen tube: smooth map, open
model-open image, smooth inverse on that image, left inverse throughout the
model region, unchanged core, correct face/off-face placement, containment, and
frontier-adapted normal slices for every placement. Injectivity is derived.
The equivalence records that this residual remains the central HA0b problem.

## Proved supporting construction

Compactness of the actual disks; finite pairwise disjoint open supports inside
`C.G`; localization of every supplied collar field to one core; injectivity from
the inverse; field-by-field finite assembly and disjoint tube images; empty
batch. Also an actual smooth strata-preserving frontier projection
`w ↦ C.fflow (w, N.c - N.ρ w)` which fixes the attaching core. Projection is only
boundary data and is not asserted to have a tubular inverse.

## Required next mathematical input

A genuine five-dimensional single-core tubular construction, with trivialized
normal directions, injectivity and smooth inverse through the physical boundary,
plus half/mixed-corner compatibility. It must extend beyond the unit core and
cover the fixed radius-40 parameter model while fixing the core. The frontier
projection alone cannot provide a rank-preserving relative tube correction.
Existing four-dimensional frame and arc-tube suppliers do not match this type;
existing neat-tube constructions require an initial tube. See `PLAN.md` and
`REPORT.md` for exact construction/reuse analysis. No new task is dispatched.

## Official evidence

Final successful receipts (all exit 0):

* `build/HTCompact-002.json`
* `build/HTLocal-001.json`
* `build/HTMain-001.json`
* `build/HTCollar-001.json`
* `build/HTProjection-001.json`
* `build/HTEquivalence-001.json`
* `build/HTAudit-002.json`

Final throwing audit: exact conditional frozen types and singleton equivalence
PASS; 85 owned declarations including generated declarations, 34,729 closure
constants, only `propext`, `Classical.choice`, `Quot.sound`. The initial
`HTAudit-001.json` also exited 0 on the earlier four-module closure.

One failed official attempt: `HTCompact-001.json` exit 1, repaired by explicit
coordinate-projection type arguments; 1 strike for that module, none elsewhere.
No watchdog kills. The final seven source files are each 50–96 lines, below the
400-line limit. Source/receipt snapshot/log hashes were checked. No independent
review or integration is claimed. Reproduce the final audit with
`python3 environment/build.py HTAudit` from this directory.

All writes stayed in this scope. No agents, network, Git mutations, installs,
environment changes, frozen source edits or dependency rebuilds. Claude retains
leadership. No questions or permission requests remain pending.
