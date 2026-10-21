# LEAD-010 first leaf: connected actual DET working component

Author: Codex CLI 3; leader/committer: Claude. Author-verified only, 2026-10-22.
Plan: `../det_lane_plan/PLAN.md`. No Git commands or model dispatch were used.
All new files are confined to this scope and the assigned plan scope.

## Exact result and actual consumers

Namespace `Poincare4D.ActualDETLevelComponent`.

`actualDETComponentTarget_holds : actualDETComponentTarget` proves the frozen
raw original-data target. For the literal `FullLevel U g c` in the same capped W,
the inherited-topology `connectedComponent v₀` is path connected, Hausdorff,
second countable, and carries an actual C∞ four-dimensional halfspace atlas.
Its literal inclusion into native W is C∞. Its manifold boundary is precisely
the inverse image of `range bottom ∪ range top`.

Inputs are P's original C∞ Euclidean4 atlas, T2 and second countability, original
U and g, smoothness of g, and its original three-stratum regularity at c. There
is no component openness/manifold certificate, group, disk, or cancellation
success hypothesis. Neither W nor this possibly boundaryful component receives
a Boundaryless instance. The component point set contains only the original
level point and its component membership, not regularity certificates.

`original_indexTwo_belt_component` and
`original_indexThree_attaching_component` are actual downstream consumers.
They start from `OriginalMorseData U g f₀ f₁` and the actual index-2/index-3 chart.
The existing original-data gap/shrinking producer supplies `RegularSphereChart`
and the three global sphere-level regularities. The **raw target theorem** is
then applied to the actual belt/attaching resident. Each entire S² factors into
that connected ambient as a continuous closed embedding, with pointwise
equality to the original sphere map after forgetting the component subtype.
No desired factorization or sphere-level regularity is an extra input.

This selects a connected component at each sphere's original (possibly shrunk)
local energy. It does **not** put all belts and attaching spheres at one common
middle level or prove that they occupy a single component. Those are separate
open geometric obligations in the plan.

`actual_bottom_component_resident` instantiates the raw theorem on the actual
capped cylinder over Euclidean4, original first-spatial-coordinate function and
literal bottom resident. It has no geometric success input, demonstrating that
the raw hypotheses and boundary case are simultaneously realizable.

## Leaf DAG

```text
existing actual full-level atlas + original three-stratum regularity
  -> actual_level_component_isOpen
  -> actual_component_environment
  -> actualDETComponentTarget_holds [exact frozen raw Target]
  -> RawDETComponentConsumer [exact type, no added premise]

original Morse data + actual 2/3 chart
  -> existing RegularSphereChart/global sphere-level regularity producer
  -> raw Target at actual belt/attaching resident
  + connected S² -> literal componentLift -> preserved closed embedding
  -> original_indexTwo_belt_component / original_indexThree_attaching_component
```

The only component topology argument is the actual level atlas's local path
connectedness, which makes connected components open, followed by the genuine
open-submanifold atlas and boundary restriction. The sphere factorization uses
the connected image theorem; closed embedding is preserved by codomain
restriction through the actual subtype embedding. No group conclusion is drawn
from those topology facts.

## Reproducible receipts

Official compiler: Lean 4.35.0 Release, arm64, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Run from this scope through `python3 environment/build.py MODULE`.
The wrapper records the exact invocation, source snapshot, source/env/log/object
SHA256, timestamps and exit status; every attempt is retained.

| Check | Successful receipt | Result |
|---|---|---|
| Raw Target, frozen before proof | `build/ActualDETComponentTarget-001.json` | exit 0 |
| First-leaf proof | `build/ActualDETLevelComponent-007.json` | exit 0 |
| Both original sphere consumers | `build/ActualDETSphereConsumer-001.json` | exit 0 |
| Actual boundary resident | `build/ActualDETComponentResident-001.json` | exit 0 |
| Exact raw consumer/types | `build/RawDETComponentConsumer-001.json` | exit 0 |
| All-owned std3/safety gate | `build/AuditDETComponent-001.json` | exit 0, ALL22 |

All final builds have zero warnings. Gate log:
`build/AuditDETComponent-001.log`. It covers all five mathematical modules,
including six internal/generated declarations; private names are not excluded
(none occurred). Only `propext`, `Classical.choice`, `Quot.sound` are allowed
transitively. Owned axiom, unsafe, partial and implementedBy declarations are
rejected. The gate's metaprogram is checking infrastructure, not a new
mathematical declaration in the owned set.

`TARGET_FREEZE.json` binds the unchanged raw Target to Target001 and the initial
plan. `build/PLAN-at-target-freeze.md` preserves that plan version; the current
plan adds an explicit universe-scope note. `verification.json` binds all current
sources and objects to the successful receipts. `DEPENDENCIES.json` records the
read-only reused object hashes and source identity with this worktree. No
dependency source was rebuilt. The wrapper pattern was copied from the assigned
`native_cancel_qregion_exit/environment` example; no foreign scope was modified.

Failures are retained: proof attempts 001–005 were elaboration/instance issues;
006 compiled with style warnings, removed in 007. The first naive textual scan
flagged `axiom` inside the audit's error string; both that diagnostic and the
corrected scan are recorded under `build/source-scan-00*.log`. The authoritative
Lean gate passed. Nothing was repaired by weakening the frozen raw Target.

## Honest remaining scope

This is a small W02 connected-ambient leaf with actual sphere consumers, not
closure of W02 or the DET lane. The old complete full-level atlas and tangent
identification were reused, not credited again. The new leaf and current
Morse-level producers use `P : Type` (universe 0); the endpoint's universe-
polymorphic binder is not discharged here.

Open: proper relative 2/3 normalization/end improvements; actual common-level
placement and shared component; working-level and protected-complement pi1;
actual framed transverse intersection/chain data and algebraic duals; framed
immersed Whitney disks/towers; actual-to-candidate zero-framing and relative
attaching comparison; universal Casson pair standardness; PRT-corrected DET
with geometric duals; topological geometric 2/3 cancellation; compatible proper
infinite assembly and SAME-W product. The plan freezes the existing exact
`CoreCassonTarget.candidate_cassonHandle_standard` Prop as the Casson request,
but does not claim a proof or Claude's acceptance of that model interface.

The original topological Poincare theorem is incomplete and unsubmitted.
Independent semantic review and checkpoint commit remain with the leader.
