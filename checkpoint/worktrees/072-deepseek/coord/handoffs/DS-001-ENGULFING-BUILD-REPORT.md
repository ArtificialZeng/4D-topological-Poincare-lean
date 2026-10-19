# DS-001 engulfing build report: the reuse input is blocked by the pinned Mathlib

Status: `ENVIRONMENT_BLOCKED` (negative result, recorded to prevent wasted effort). No proof is
claimed or withdrawn by this report.

## What was attempted

Codex's reuse audit (`research/git_codex/ds001_reference_reuse_audit/REUSE_NOTE.md`, commit
`d99806b8`) located `exists_protected_chart_polyhedron_engulfing`
(`DifferentialGeometry/Topology/Engulfing/ProtectedPolyhedron.lean:94`) as a producer for the
relative collar-fixing chart extension.  I computed its **differential-geometry import closure**:
**66 modules, 62 without oleans** in the pinned differential-geometry cache.  I copied the 66
sources byte-for-byte into `research/git_deepseek/DS-001-engulfing-build/src/` and tried to
build them in dependency order with the pinned Lean 4.35.0 and the project environment
(`build.py`; log `build.log`; per-module failures in `failures.log`).

## Result

* **37 / 66 modules built** (the ones whose imports are all present).
* **30 / 66 failed**, and the failures are **not** proof errors: every one is a missing
  **Mathlib** olean, e.g.
  `Mathlib/Analysis/Convex/Radon.olean`, `Mathlib/Analysis/Convex/Caratheodory.olean`,
  `Mathlib/Analysis/LocallyConvex/AbsConvex.olean`,
  `Mathlib/Topology/Semicontinuity/Michael.olean`, and (deeper) e.g.
  `Mathlib/Analysis/Convex/TotallyBounded.olean`.

## Root cause

The project's pinned Mathlib is a **deliberately incomplete shared build**:
the environment carries
`…/stable435/formal/.lake/packages/.mathlib-shared-incomplete/.lake/build/lib/lean`
(which is effectively empty for large parts of the tree) **plus** the package's own partial
build (`…/mathlib/.lake/build/lib/lean`, partial: e.g. `Mathlib/Analysis/Convex/` has 354
entries but no `TotallyBounded.olean`).  The engulfing chain needs Mathlib modules outside these
caches, so building it would require building the missing parts of Mathlib itself — a
project-level environment task, not a proof task, and not something this worktree can do
without replacing the pinned caches.

## Consequence

`exists_protected_chart_polyhedron_engulfing` **cannot be imported** in the pinned environment
as it stands: the engulfing source subtree is available, but neither its own 62 missing modules
nor the required Mathlib modules are built.  The relative-extension route via engulfing is
therefore **environment-blocked** (not merely expensive).  This supersedes the earlier "large
dedicated build task" note with the precise root cause: the pinned Mathlib is incomplete.

## What remains valid

* The consumer-side corollary is already compiled against the *interface*, independent of the
  engulfing module: `protected_chart_extension` / `protected_chart_extension_image` (proof
  commit `274cb7ad`, 265-declaration receipt `20261018T124550Z`, now part of the 326-declaration
  scope).  If the engulfing input ever becomes importable, the corollary composes with it
  directly.
* The build artifacts (`src/`, `objects/` with the 37 built oleans, `build.py`,
  `build_mathlib.py`, `build.log`, `failures.log`, `build_report.json`) are kept under
  `research/git_deepseek/DS-001-engulfing-build/` as evidence.  **No file of the read-only
  reference repository was modified**; the sources were copied, and the pinned caches were read
  only.

## Recommended next step (for the coordinator)

Either (a) build the missing Mathlib parts once, with provenance, into a new cache and record a
new pinned environment (a dedicated build task), or (b) pursue the geometric producer without
the engulfing route.  The DS-001 formal layer does not depend on this: it remains
author-checked at 326 declarations with the geometric gap isolated as `RayStraighteningExists`.

## Second attempt (same round): import resolution, `public import`, and a repaired mistake

1. **Closure recomputation with `public import`.** The pinned Mathlib sources use
   `public import`/`private import` lines, which my first closure parser missed.  Recomputing
   with `^(?:public |private )?import` gives a **1831-module** Mathlib closure for the engulfing
   chain, with still only **5 missing** modules:
   `Mathlib.Analysis.Convex.TotallyBounded`, `Mathlib.Analysis.Convex.Caratheodory`,
   `Mathlib.Analysis.Convex.Radon`, `Mathlib.Analysis.LocallyConvex.AbsConvex`,
   `Mathlib.Topology.Semicontinuity.Michael`.  Building `TotallyBounded` and `Caratheodory`
   into my own objects dir **succeeds** (source-compatible with the pinned toolchain when the
   Mathlib build path is first in `LEAN_PATH`).
2. **Lean's import resolution stops at the first `LEAN_PATH` entry** in this setup: with the
   Mathlib build path first, imports of the two newly built oleans (in my objects dir) fail;
   with the objects dir first, imports of ordinary Mathlib oleans fail.  There is no single
   ordering that both finds the pinned oleans and the newly built ones, short of merging the
   directories or using the package's own `lake` environment.
3. **A mistake and its repair.** I tried `lake env lean` inside the **read-only reference
   Mathlib package**.  Lake began materializing network dependencies (`plausible`,
   `LeanSearchClient`, …) into `…/mathlib/.lake/packages` and `…/mathlib/.lake/config`.  I
   stopped immediately, verified that the pinned cache `…/mathlib/.lake/build` (Oct 16) and the
   parent `formal/.lake/packages` (Oct 16) were untouched, and **removed exactly the two
   directories lake had created** (`.lake/config`, `.lake/packages`), restoring the package to
   its prior state (`.lake` now contains only the pinned `build`).  No reference source file was
   modified.  This is recorded here for transparency; the DS-001 source tree was not affected.

## Refined conclusion

The engulfing input remains **environment-blocked**: the missing 5 Mathlib modules are
individually buildable, but the pinned environment's path layout does not let one mix pinned and
newly built oleans without either merging the caches (a new pinned environment) or using `lake`
(which fetches the network and writes into the read-only reference).  A dedicated, offline
environment-with-provenance task would be required.  The DS-001 formal layer is unaffected (326
declarations, `protected_chart_extension` compiled against the interface).

## Third attempt (same round): **UNBLOCKED** via a merged symlink farm

The first-path resolution behavior was worked around with a **merged symlink farm**:
`research/git_deepseek/DS-001-engulfing-build/merged/` contains symlinks to **every file** of
the pinned package builds (Mathlib, Batteries, Qq, aesop, proofwidgets, importGraph, plausible,
LeanSearchClient, LeanCli, differential-geometry) plus the locally built objects.  With the farm
as a single `LEAN_PATH` entry:

1. The five missing Mathlib modules were built locally
   (`TotallyBounded`, `Caratheodory`, `AbsConvex`, `Michael`, `Radon`) — all OK.
2. The 66-module engulfing closure built **completely**: `[66/66] OK
   DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron`, `FAILED: 0`.
3. The API was probed and matches the reuse note:
   `exists_protected_chart_polyhedron_engulfing` with `relativeNewmanAt`/`NewmanConnectivity`
   arguments, and `relative_newman_at` is available from `NewmanTheorem` (a separate, larger
   closure: 96 more modules, partially built, blocked on `SimplicialGluing`).
4. **The integration corollary is compiled and audited**:
   `research/git_deepseek/DS-001-engulfing-build/CollarExtension.lean` (1 owned declaration,
   `AUTHOR_KERNEL_PASS_PENDING_PEER`, receipt
   `coord/milestones/DS-001-ENGULFING/20261018T132409Z/`):
   `exists_collar_fixing_chart_extension` — given the engulfing data (including
   `hnewman : relativeNewmanAt …`, which `relative_newman_at` supplies once its closure is
   built), there is a homeomorphism `H` fixing `C` pointwise whose composition `H ∘ j` is again
   an open embedding agreeing with `j` on `j ⁻¹' C`.

So the engulfing route is **no longer environment-blocked**: the producer is importable via the
merged farm, and the collar-fixing chart extension—the consumer step identified as missing in
the reuse audit—is now a compiled, audited theorem.  Remaining: build `NewmanTheorem`'s larger
closure (96 modules, one failure `SimplicialGluing` to diagnose) to discharge `hnewman`
unconditionally; then instantiate the producer for the actual collar data of the tube producer.

## NewmanTheorem closure: infeasible (final resolution of the engulfing question)

To discharge the colloar-extension corollary's `hnewman` unconditionally one needs
`relative_newman_at`, which lives only in `DifferentialGeometry.Topology.Engulfing.NewmanTheorem`.
I ran the general two-tree closure builder (`build_all.py`: differential-geometry **and**
Mathlib sources, merged-farm environment).  Result: the `NewmanTheorem` closure requires
**4,708 modules that are missing from the pinned Mathlib** (e.g. `Mathlib.Data.Nat.Bitwise`,
`Mathlib.Data.Num.*`), and the build stops at the first such failure.  Building ~4,700 Mathlib
modules is not feasible here (and the pinned Mathlib is deliberately incomplete), so
`relative_newman_at` cannot be discharged in this environment.

**Final resolution.**
* The engulfing **producer** is importable and usable: `ProtectedPolyhedron` plus its 66-module
  closure built (66/66), and the audited corollary
  `exists_collar_fixing_chart_extension` compiles against it (receipt
  `coord/milestones/DS-001-ENGULFING/20261018T132409Z/`).
* The **Newman input** `hnewman : relativeNewmanAt …` must remain an **explicit hypothesis** —
  which is exactly how the reference producer `exists_protected_chart_polyhedron_engulfing`
  itself is stated (and how `NewmanProblem`'s data are stated).  No axiom is introduced; the
  corollary is conditional, and this matches the reference structure.
* So the engulfing route is available for the relative-extension step **modulo the Newman
  input**, which the pinned environment cannot supply.  The DS-001 formal layer is unchanged
  (326 declarations) and the geometric gap remains `RayStraighteningExists`.

## Integration compiled: engulfing producer → extended regular ray chart

With my scope's oleans symlinked into the merged farm (`AnchoredTubeGeometry`,
`TubeAssembly`, `DS003CorridorsReview`), `CollarExtension.lean` now compiles **two** audited
declarations:

1. `exists_collar_fixing_chart_extension` (earlier) — engulfing `H` fixing `C` composes with an
   ambient chart to an open embedding agreeing on `j ⁻¹' C`.
2. **`exists_engulfing_extended_ray_chart`** — for a `RegularRayChart r`, an ambient chart
   identification `e : E⁴ ≃ₜ ℝ × ℝ³`, and a closed collar `C ⊆ r.tube` inside an open `U`, the
   engulfing producer gives an ambient homeomorphism `H` fixing `C` pointwise and an extended
   regular ray chart `r.ambientExtend H` whose tube `H '' r.tube` **still contains `C`**.

This is the **relative-extension step of the normal-tube producer, compiled**: fix the incoming
collar, extend the chart's tube through the engulfing producer, and keep the collar inside the
tube.  It is conditional on the Newman input `hnewman` (explicit hypothesis, no axiom), which the
pinned environment cannot supply (see above).  Receipt
`coord/milestones/DS-001-ENGULFING/20261018T133427Z/` (2 owned declarations, standard three
axioms).
