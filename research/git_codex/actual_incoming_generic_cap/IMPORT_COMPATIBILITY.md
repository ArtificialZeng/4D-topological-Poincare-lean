# Duplicate historical module reconciliation

OriginalGenericCapAvoidanceTarget-001 failed before elaboration: old CapPairingCompletionCharts and canonical NativeInteriorCharts both define the same full namespace. Source files checked byte-identical SHA256 e05608b3147368c360573b43d4c194891ff5f655e09f30db9fd5a82295578f5f.

/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_pairing/source/CapPairingCompletionCharts.lean

/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_completion/source/NativeInteriorCharts.lean

This exclusive scope adds an import-only CapPairingCompletionCharts which imports canonical NativeInteriorCharts. It defines no constants and changes no mathematics; original files and artifacts are preserved. Existing names refer to the exact canonical declarations. The actual combined target and raw proof are recompiled. No global dependency tree is overwritten or bypassed.
