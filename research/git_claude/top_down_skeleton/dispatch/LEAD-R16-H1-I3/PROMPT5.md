# LEAD-R16-H1-I3, continuation 5 (time box: 110 minutes) — ONE environment first, then the five leaves

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `I3C`.
Run 4 is NOT accepted yet: the lead's gate (it imports EVERY source module of the scope under the scope's current
`environment/environment.json`) failed at once with `unknown module prefix 'GPLGlobalResult'`. You switched the scope to the
"planar supplier" environment because the broad path timed out under load (the machine was overloaded then — load 70; it is
back to normal), so the scope now holds modules built under two different environments. A scope must have ONE environment
under which all of its source modules build and the audit runs; receipts bound to a superseded environment do not count.
T0 (first 20 minutes, mandatory). Make `environment/environment.json` a single union path that serves every module of the
    scope (the earlier broad path plus what continuation 4 added; remember that the first `DifferentialGeometry` / `Mathlib`
    directory on the path wins — keep the union overlay ordering that worked before). Re-run the official builds of every
    module whose receipt was made under the other environment, in dependency order, then `I3CAudit4` again; record seconds
    per module. Say in the final message "ONE ENVIRONMENT: all N modules rebuilt/verified" or what failed. Nothing below
    counts before this.
Then the five leaves left by `i3GeometryW_of_boundary_selection_and_cut_updates` (`LEAVES_I3.md`), in this order; stop one only
at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. `DisjointAnchoredBoundariesLeaf R`: you have it for at most one mark; for a finite family the boundary circles lie in a
    4-dimensional frontier — separate them by the 1 + 1 < 4 general position (the same circle specialisation of your disk
    theorem that the I5 worker is building now in `codex-2/research/git_codex/lead_h1_i5_chain_r16_cx` for
    `I5InteriorCircleGermApproximationLeaf`; read-only — if it is built when you get there, import it; otherwise prove the
    small version you need and say so).
T2. `AnchoredContourLocalChartsLeaf R` (it discharges the finiteness leaf): local charts of the contour set from frontier
    transversality, which `diskGeneralPosition_holds` provides (`regular`).
T3. `BoundaryEncounterSelectionLeaf R`, `InteriorCutUpdateLeaf R`, `HalfCutUpdateLeaf R`: the selector and the two update
    steps of your scheduler on the actual handle results.
T4. `i3GeometryW_holds (R)` with no hypothesis if all five close; otherwise `LEAVES_I3.md` with the count before / after.
Final message ≤ 14 lines, starting with the T0 line, then "I3: CLOSED" or "I3 open leaves: 5 → N".
