# Environment compatibility: my boundary-curve line + Codex-4's fixed-curve line

## Problem (found before the freeze)

Two committed environments must be loaded together:
- mine: `actual_original_opposing_boundary_curve` (`b8c1bd4b3`), which is root's original foldback line;
- Codex-4's: `actual_fixed_curve_cap_avoidance` (`agent/codex-4` `d89e095ff`).

They cannot be naively concatenated.

| attempt | result |
|---|---|
| own + Codex-4 path first + my remaining dirs (probe `001-Feasibility`) | import FAILS: `CapPairingCompletionCharts` (codex-desk) and Codex-4's `NativeInteriorCharts` (`codex-2/manifold_relative_completion`) both define `ManifoldRelativeCompletion.EFour` |
| own + my path first + Codex-4's remaining dirs (diagnostic, plain `lean`) | import FAILS: flat `ProperCoreExtension` (via my side's `ActualWPackage`) and `Poincare4D.Freedman.Proper.ProperCoreExtension` (via Codex-4's stub `ActualWPackage`) both define `ProperCoreExtension.coreInPuncture` |

**Diagnosis.** Module names that occur in both import closures but resolve to different oleans: `NativeInteriorCharts`, `CappedBoundary`, `CappedEndTransfer`, `ActualWPackage`, `ActualNativeClusterComparisons`.
- My closure uses ZERO constants from any of them, and none from `CapPairingCompletionCharts`.
- Codex-4's closure uses 24 constants from its `NativeInteriorCharts` (`EFour`, `fourCoordinateChart`, `nativeInteriorChart`, …).
- Those same 27 declarations also exist in `CapPairingCompletionCharts`, the same source under another module name.

## Route used

`environment/environment.json` has the following order:
1. `environment/overlay/` — ONE symlink: `NativeInteriorCharts.olean` → `codex/research/git_codex/actual_native_interior_pair/objects/NativeInteriorCharts.olean`, the version my committed line loads.
2. Own `objects/`.
3. Codex-4's committed LEAN_PATH, verbatim (1088 entries).
4. The 12 remaining directories of my committed LEAN_PATH, in order.

Lean 4.35 and Mathlib are the same as in both suppliers. Nothing was rebuilt; no other author's file was modified.

## Certification (`environment/check_env.py`, output in `build/diagnostics/ENV_CHECK.txt`)

Closure dumps are made under each committed environment and under this one. Each lists every constant of the transitive closure with its module, type `Expr.hash` and value `Expr.hash`.

- The final producer `opposingBoundaryAvoidingCapTarget_holds` has a closure of **88928** constants:
  - 88920 lie in a side closure (mine 83120, Codex-4 51139; the 45339 common constants are identical between the sides). Every one has the SAME type/value hash as in EVERY side closure that contains it.
  - The remaining 8 are owned.
  - **MISMATCH/UNVERIFIED: 0.**
- **Modules.** The final environment loads 9471 modules.
  - Byte-different (sha256) from my env: `ActualNativeClusterComparisons`, `ActualWPackage`, `CappedBoundary`, `CappedEndTransfer`. My closure uses 0 constants from them.
  - Byte-different from Codex-4's env: `NativeInteriorCharts`.
  - All others are byte-identical: 7953 versus mine, 9352 versus Codex-4.
  - 18 flat modules of my old closure are no longer loaded. My closure used none of their constants.
- **Relocated constants.** Exactly 24, all from Codex-4's side: `NativeInteriorCharts` → `CapPairingCompletionCharts`.
  - All 27 declarations of Codex-4's `NativeInteriorCharts` exist in `CapPairingCompletionCharts` with the SAME names.
  - Their full printed types and values are EQUAL, modulo the hygienic binder-name prefix `_@.<module>.` (binder names are irrelevant to kernel typing).
- **Gate.** The gate's ENVIRONMENT clause additionally THROWS if any closure constant comes from one of the five differing modules. Result: 0; `CapPairingCompletionCharts` contributes 24.

**Soundness argument.** Every non-owned constant in the final closure has the type and value under which it was kernel-checked in its own committed environment. Every dependency of it has the same type and value in the final environment. The owned constants are kernel-checked in this environment.

**Upstream note (not mine to fix).** My committed line already loads `NativeRankCore`, compiled against the `codex-2` `NativeInteriorCharts`, next to the `codex` `NativeInteriorCharts`. It is harmless there because nothing used those constants. A future library-level cleanup should give the two `NativeInteriorCharts`, and the flat and namespaced `ProperCoreExtension` chains, distinct names or one canonical version.
