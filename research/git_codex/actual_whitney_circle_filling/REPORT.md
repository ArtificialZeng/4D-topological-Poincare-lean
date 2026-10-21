# LEAD-014: Whitney circle, continuous filling, framing obstruction core

Author: Codex CLI 3; leader/committer: Claude. Author verification only.
Parent W02 checkpoint: leader-provided `6985f7782`.
Plan update: `../det_lane_plan/PLAN.md`, LEAD-014 checkpoint section.

## Exact delivered result

Namespace `Poincare4D.ActualWhitneyCircle`.
The unchanged raw Target is
`whitneyCircleCoreTarget := whitneyCircleFillingTarget ∧ boundaryFrameExtensionTarget`.
It was compiled as Target001 and frozen in `TARGET_FREEZE.json` before proof.

Given two continuous **embedded** interval arcs in a Hausdorff simply connected
space, with common endpoints and no other mutual intersections,
`whitneyCircleFillingTarget_holds` constructs:

- a closed embedded circle with exact upper/lower arc formulas;
- image exactly the union of the original entire arc images;
- a continuous closed disk in the SAME space, agreeing on the entire circle.

The proof constructs the circle from its semicircle coordinates, including
corner continuity and injectivity, before invoking actual loop contraction and
the existing disk-extension theorem. The generic core is universe-polymorphic
and has no dimension gate or Boundaryless hypothesis.

`boundaryFrameExtensionTarget_holds` proves precisely:

```lean
∀ γ : C(Circle,Circle), BoundaryFrameExtends γ ↔ γ.Nullhomotopic
```

This is the obstruction criterion for a **specified normalized boundary section
in a specified oriented normal trivialization**. It is not assumed always true:
`constant_boundary_frame_extends` gives extendible sections;
`identity_boundary_frame_does_not_extend` proves nonextension of the once-turning
section using the actual fundamental group of the circle. The relative Euler
integer and the actual Whitney section have not been constructed or identified.

## Actual consumer edge and named missing input

`actual_component_whitney_circle_core` is a conditional Core theorem on the
literal `FullLevel U g c` in the original capped W. It consumes original smooth
g/three-stratum regularity and `A : CleanArcPair (FullLevel U g c)`.
`componentArcPair` constructs **both entire arcs in one component** using their
actual common endpoint. No component-membership success premise is supplied.
The theorem reuses the previous W02 environment (including its native inclusion
and exact physical boundary), proves the actual closed embedded circle there,
and fills it in that same component. Forgetting the component subtype gives
exactly the original circle pointwise.

The group premise is deliberately named and unresolved:

```lean
ActualWorkingComponentSC U g c v₀ :=
  SimplyConnectedSpace (ActualDETLevelComponent.LevelComponent U g c v₀)
```

It is SC of the actual four-dimensional component, not SC of five-dimensional
W. No inference from W to the working component is made.

The removed edge is therefore:

```text
clean actual full-level arcs + original level regularity
  -> both arcs in their shared-endpoint component [constructed]
  + ActualWorkingComponentSC [OPEN G premise]
  -> actual embedded circle and continuous initial disk in that SAME component
```

This is the continuous-boundary/filling prerequisite for T's subsequent relative
manifold general-position and Whitney-boundary-germ producer. It does not yet
meet the Euclidean-chart/protected-collar inputs of existing
`ContinuousWhitneyFilling` / `SimultaneousWhitneyPosition` directly; that adapter
is explicitly OPEN. `LEAF_SELECTION.md` records why the full preferred T
candidate could not honestly be obtained from the current producers alone.

## Scope boundary: full preferred T candidate remains open

This checkpoint is a bounded T-circle/obstruction subleaf, **not** a framed
immersed Whitney-disk existence theorem. The raw arc data is geometric input,
not a disk/embedding success certificate. Still unproduced:

- clean arcs on the actual sheets from an arbitrary opposite-sign transverse pair;
- locally flat Whitney boundary and prescribed smooth/topological normal germ;
- a generic immersed disk in the actual manifold relative to that germ;
- its actual normal bundle/trivialization, Whitney section and relative Euler number;
- controlled twists making the required framing extend.

Opposite signs are not required for the weaker topological circle construction;
they have not been inserted as an unused premise or equated with vanishing
framing obstruction. Embedded circle does not assert local flatness for wild
input arcs. Continuous disk does not assert immersion or embedded interior.
These distinctions follow [PRT 2025 §3, p.13](https://www.maths.gla.ac.uk/~mpowell/s00029-025-01069-y.pdf#page=13):
framing refers to extension of the prescribed Whitney section, not an arbitrary
independent trivialization. The implemented criterion begins only after such a
normalized section is actually specified.

No proof of good-group PRT Definition 3.2, Casson standardness, DET, W11
cancellation, or W12 product is claimed. CL-Q-CORE is Claude's and untouched.
The native W02 consumer is Type 0; the generic circle core is Type u. The
original topological Poincare theorem remains incomplete and unsubmitted.

## Official builds and receipts

Lean 4.35.0 Release, arm64, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Every build was sequential through `python3 environment/build.py MODULE` from
this scope. No dependency rebuild or concurrent Lean process was started here.

| Check | Final receipt under this scope | Result |
|---|---|---|
| Frozen raw Target | `build/WhitneyCircleTarget-001.json` | exit 0 |
| Circle construction / exact image | `build/WhitneyCircleGeometry-002.json` | exit 0 |
| Filling and framing obstruction | `build/WhitneyCircleFilling-002.json` | exit 0 |
| Actual W02 component consumer | `build/ActualWhitneyCircleConsumer-003.json` | exit 0 |
| Real four-space and framing examples | `build/WhitneyCircleResident-002.json` | exit 0 |
| Exact raw consumer / printed types | `build/RawWhitneyCircleConsumer-001.json` | exit 0 |
| All-owned std3/safety gate | `build/AuditWhitneyCircle-001.json` | exit 0, ALL76 |

All final builds have zero warnings. The gate covers all six mathematical
modules, including generated/private declarations (private names were not
excluded). It allows only `propext`, `Classical.choice`, `Quot.sound` transitively
and rejects owned axioms, unsafe, partial and implementedBy declarations. The
checking metaprogram itself is infrastructure, not an owned mathematical result.
`build/AuditWhitneyCircle-001.log` lists every declaration and each module count.

`actual_fourSpace_circle_filling` instantiates the target with genuine upper and
lower semicircles in `ℂ × ℂ`, a real four-dimensional simply connected space,
without any filling or embedding-success premise. It is a nonvacuity example,
not a replacement for the literal native W consumer.

`verification.json` binds current source/snapshot/environment/log/object hashes
to these successful receipts. `DEPENDENCIES.json` pins read-only reused source
and resolved object hashes, including the prior W02 module. The official wrapper
retains every failed source snapshot/log/receipt. Intermediate failures were
projection/continuity elaboration, one missing import, a nested structure-proof
elaboration issue, and example-coordinate coercions; the frozen raw Target was
never weakened. A successful intermediate native build's unused-binder warnings
were removed in final 003. No old proof or reference source was edited.

No Git commands, model dispatch, pushes, coordination-file edits, or writes to
other worktrees occurred. Independent semantic review and checkpoint commit
remain with Claude.
