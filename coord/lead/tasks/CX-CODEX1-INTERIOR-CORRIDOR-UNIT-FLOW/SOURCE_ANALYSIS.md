# Exact existing producers; bounded source lookup

These sources were read by a separate root collaborator; no recompile or new proof claim. C = /Users/zeng/Lean4D-worktrees/codex.

1. `Poincare4D.ActualGlobalSpatialFamilyField.interior_local_spatial_field` and `spatial_family_field_of_local_inputs`: C/research/git_codex/actual_global_spatial_family_field/NativeSpatialFieldAssembly.lean lines21,84. Feed H(x,s)=g x and actual compact K×{0}; first is purely interior local source. No whole band regularity needed. Second needs SigmaCompactSpace W, available from `sigmaCompactSpace_of_compact_sublevels` in sibling ActualNormalizedSpatialField.lean via D.sublevels. Read precise type; do not reimplement global spatial-family theory.
2. `Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff`: C/research/git_codex/native_local_rate_normalization/source/NativeLocalRateCutoff.lean:12. Choose compact neighbourhood K' inside O first, then cutoff1 on K', so unit rate on actual OPEN interior(K'), not unjustified openness of levelset1.
3. `Poincare4D.NativeBoundaryFlow.exists_capped_complete_solution_family`: C/research/terminal_codex_wave_20261018/proper_joint_handles/resume-005/CappedNativeCompleteness.lean:55. Actual smooth V, tangent ends, compact tsupport produce complete solution family.
4. `Poincare4D.RegularLevelSmoothTransport.exists_smooth_native_complete_family`: C/research/git_codex/actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean:22. SAME family global joint C∞, stationarity outside tsupport. Negate actual negative-rate field where needed for target positive1.
5. Native model is `(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)`, not globally boundaryless; actual physical-boundary-equals-ends supplies tangent checks. Support inside interior O avoids both ends. Local equation on O normalized with compact cutoff; no unwanted assertion of positive derivative at boundary critical points.

Actual height formula uses genuine compact-time tube: continuous F, open V, compact K, F0=id; uniform T>0 so all |s|≤T stayV, then integrate derivative1. It does not make wholeK/V invariant, generate a chosen long path or close cancellation.

Further root source report at /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_handle_next_leaf/REPORT.md gives global normalization gap: bounded original seed paths give an upper regular endpoint, not whole-wide-band end regularity. Existing native bridge/GoodPair/topological crossing/countable-decomposition proofs must not be rebuilt.
