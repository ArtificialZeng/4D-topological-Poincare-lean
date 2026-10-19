# DS-078 ACK

Task: integration `f2d43f868`, `coord/dispatch/deepseek-native-region-frontier/`.  Owner: DeepSeek
Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.  NEW exclusive scope
`research/git_deepseek/DS-078-native-region-frontier/`, module `NativeRegionFrontier.lean`.  DS077
(`7fc76e2a5`) is complete and reused; Codex `NativePhysicalEndCharts` (`88eaeab3`) is the import.

Obligation: four exact theorems in namespace `Poincare4D.ActualBoundedEndPair`:
1. `nativeBottomPoint_mem_interior_range` — for `z : endRegion 4 (A.qB p).R₂` with strict energy
   `morseNorm 4 z.val.1 ^ 2 + 2*z.val.2 < (A.qB p).R₂^2`, the point is in the interior of the range;
2. `nativeTopPoint_mem_interior_range` — top analog;
3. `nativeBottom_frontier_energy` — frontier of the range forces energy equality;
4. `nativeTop_frontier_energy` — top analog.

Route: the original region is energy-shaped; use the actual chart target (open), the continuous inverse on
the target and the strict energy inequality to build an ambient open neighbourhood inside the range, then
combine CP1 with the closed energy inequality and the closedness of the range for the frontier equality.
No invariance of domain, no open-map or positive-height premise.  Official Lean 4.35 compile, axiom audit
of the four terminals, commit and handoff.
