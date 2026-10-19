# CL-003-COMPACTTHREADFLAT — actual compact-neighbourhood consumer

Owner: Claude, existing `/Users/zeng/Lean4D-worktrees/claude`, branch
`agent/claude`. No review wait: use the author-compiled candidates below now.
This is your next real proof task, not a request to reread the project.

Dependencies: flatness `2667e693662ed577bd2290d9e80d8c7e422ffc8a`, handoff
`43702f561b85a25a3f2277d31c94fcc2c1af7bff`; selected disks and nullity already in
`DesignThreadDisks`; compact-neighbourhood proposal
`8ebcc69ecad106c250a6acc4a460cc53b8c99a3b` accepted as the next bounded route.

Write NEW files only:

- `research/git_claude/shrinking/DesignCompactThreadNeighborhood.lean`
- `research/git_claude/shrinking/DesignCompactThreadFlat.lean`
- `research/git_claude/shrinking/design-compact-thread-build/`
- your own task ACK/handoff in `coord/handoffs/`.

Do not edit existing mathematical sources. If a concrete upstream API defect
forces a change, report the exact signature and proposed scoped change. Routine
file creation, Lean compilation and local Git commits in this scope are already
authorized and do not require another root-apply question.

## The defect this task must resolve

`IsFlatTwoCell` is interior flatness: an open embedding of the entire Euclidean
four-space carrying the standard planar closed disk onto the original set.
The original root disk meets the frontier of `D.stage e 0`. Ambient flatness and
an ambient relative near-homeomorphism therefore do NOT establish that this disk
is an interior flat cell of the compact subtype `D.stage e 0`.

Use a larger compact neighbourhood **K**, and the literal restricted map
`restrictPiece (D.designQuotMap e he) K : K → (D.designQuotMap e he '' K)`.
Retain the same selected disks, original design, original quotient and metrics.
Do not replace the quotient by a chosen homeomorphism or assume the desired
flatness/relative-near-homeomorphism conclusion.

## Delivery A — actual compact neighbourhood and subtype flatness

Under the same existing variables

```lean
open Set Metric Topology Function
open Poincare4D.BingShrinking Poincare4D.BingShrinking.Whitehead
variable (D : DesignTree) {X : Type*} [MetricSpace X]
  (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)
include he
```

prove this exact minimum terminal (name/namespace may follow your usual layout):

```lean
theorem exists_compact_thread_neighborhood :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∀ i : D.ThreadDiskIndex,
        IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i}
```

Construct K concretely as `e '' Metric.cthickening δ (solidTorus 2)` for a
produced positive δ whose closed thickening is compact and lies in `e.source`.
If a different explicit compact enlargement simplifies the implementation,
retain the same terminal and document its construction; no abstract existence
or flatness premise may be introduced.

Suggested reusable producer: construct an actual
`eK : OpenPartialHomeomorph Ambient K`, with `solidTorus 2 ⊆ eK.source`,
`∀ p ∈ solidTorus 2, (eK p : X) = e p`, and the literal identities

```lean
∀ i : D.ThreadDiskIndex,
  D.threadDisk eK i = {x : K | (x : X) ∈ D.threadDisk e i}
```

Then reuse `D.threadDisk_flat eK ... i` from `2667e693`. The chart into K has
to be constructed through its open interior, not by pretending that inclusion
of an arbitrary closed subtype is an open embedding. `Nonempty` witnesses for
partial-homeomorphism defaults must be derived from the nonempty original
solid torus. Do not assume ambient X is proper or locally compact; the needed
compactness is constructed in Ambient and transported by the original chart.

Relevant APIs only:

- `D.stage_zero_eq e`, `D.stage_subset_stage_zero e`,
  `D.threadDisk_subset_core e`, `D.χ_spec`, `D.χe_source`.
- `isCompact_solidTorus 2`;
  `IsCompact.exists_cthickening_subset_open` and
  `IsCompact.exists_isCompact_cthickening` in Mathlib
  `Topology/MetricSpace/Thickening.lean:426,432`; combine the positive radii if
  needed. `self_subset_thickening` and
  `thickening_subset_interior_cthickening` give genuine interior room.
- `e.isOpen_image_of_subset_source`, `e.continuousOn` and
  `OpenPartialHomeomorph.subtypeRestr` (Constructions.lean:264). The latter's
  source subtype must be open; it is not directly an operation on closed K.
- `DesignThreadFlat.threadDisk_flat` / `isFlatTwoCell_chartPlane` are the
  completed geometry, not new tasks to reproduce.

Compile, query terminal axioms, commit and hand off A immediately. Continue B
in your own new file without waiting for another human/root review prompt.

## Delivery B — original compact quotient map and compact image flatness

First prove this producer for any actual compact enlargement:

```lean
theorem nearHomeomorphismRel_threadDisk_on_compact
    {K : Set X} (hK : IsCompact K) (hcore : D.stage e 0 ⊆ K)
    (i : D.ThreadDiskIndex) :
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K)
      {x : K | (x : X) ∈ D.threadDisk e i}
```

Use `nearHomeomorphismRel_restrictPiece_off` with C=K. For the root disk use
`D.shrinksInside_rel_stage e he`; for a high-child disk use
`D.shrinksInside_rel_disk e he (k+1) a` and the already-used shifted defining
sequence as in `DesignDiskLemma81.lean:138–149`. The stage containment comes
from `D.stage_subset_stage_zero e` followed by `hcore`. Weaken the resulting
fixed set using `NearHomeomorphismRel.mono_set`. Merely restricting arbitrary
ambient approximating homeomorphisms is insufficient: their K-image must not
be silently presumed to equal the original quotient image.

Combine A and this producer to obtain:

```lean
theorem exists_compact_thread_flat_images :
    ∃ K : Set X, IsCompact K ∧ D.stage e 0 ⊆ interior K ∧ K ⊆ e.target ∧
      ∀ i : D.ThreadDiskIndex,
        IsFlatTwoCell {x : K | (x : X) ∈ D.threadDisk e i} ∧
        NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K)
          {x : K | (x : X) ∈ D.threadDisk e i} ∧
        IsFlatTwoCell
          ((restrictPiece (D.designQuotMap e he) K) ''
            {x : K | (x : X) ∈ D.threadDisk e i})
```

The final flatness is in the actual compact image subtype `π '' K`; it follows
from `NearHomeomorphismRel.image_flatTwoCell` applied in these two subtype metric
spaces. Record continuity/surjectivity of `restrictPiece` by referencing the
existing `continuous_restrictPiece` / `surjective_restrictPiece` APIs, rather
than rebuilding them. CompactSpace instances follow from K and its continuous
image when the later assembly needs them.

## Consumer and honest limit

Freedman 1982 pp.425–428, the Step 2 flat images in the existing
`Theorem81Assembly.lean:theorem81_assembly`. These results provide the flatness
of the candidate image disks in the correct compact intermediate space.
**They do not yet prove `hflat₂` for a second quotient:** that additionally
requires constructing that original second quotient and proving its nontrivial
fibres are exactly these image disks. Do not count that fibre identification,
Step 3, the actual Freedman α identification, arbitrary Casson standardness,
DET, or original Poincaré as completed here.

Minimal reading: your latest HANDOFF/proposal, `DesignThreadFlat`,
`DesignThreadDisks` definitions, `DesignCoreBoundary` restriction theorem,
`DesignDiskLemma81` lines138–149, and only exact needed Mathlib APIs.
Do not duplicate DeepSeek's generic compact nullity work or Codex's smoothing
disk comparison. ACK, start an actual proof edit, and run an early compile.
At 45 minutes or 12 meaningful failing compiles, preserve the exact residual
and continue a disjoint ready item only after a real handoff; no open-ended
speculation or unrecorded route change.

Use official Lean 4.35.0 and your working pinned object bank. Save final source,
commands, exit status and terminal axiom queries; source-proof commit first,
then handoff citing its actual SHA. No public push, paid-API/account change,
global permission change, destructive Git operation or other author's edits.

## Checked interface environment

`environment.json` records the actual official compiler and the existing
Claude `.lake/dev-objects` plus pinned read-only dependency banks.
`Smoke.lean` contains only the two goal propositions as definitions and the
direct API `#check`s; it supplies **no proof** of either goal. The real compiler
returned exit 0 with no warnings (`smoke-result.json`, `smoke.log`). No object
bank was modified. This preflight establishes that the stated subtype and
quotient-image targets elaborate in the current environment, not that the
requested geometric construction has been proved.

## Reconcile already-started author work (2026-10-19)

Root read author contract0e3f4e70 and the actual ChartPlaneFlat diff. Continue existing `DesignCompactStep2.lean` and `design-compact-step2-build/` instead of renaming/recreating files merely to match suggested names. The specific reported strengthening `exists_flatChart_subset` in ChartPlaneFlat.lean is approved: the original isFlatTwoCell_chartPlane statement is preserved as its corollary, and range control is a concrete prerequisite for compact subtype flatness. Compile the affected original consumer once after the change. Do not recopy the geometry or redo the nullity API. The exact ambient-flatness proof2667e693 remains preserved in Git. An explicit positive radius with source inclusion is acceptable in component lemmas; the final existence theorem must produce that radius, not leave it as the original missing input.
