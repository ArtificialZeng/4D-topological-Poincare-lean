# CL-003-RELATIVE — peer-review

Owner: claude

Proof commit: `de71909965a30b9a722ba1af704783727949aa45`

State: PEER_REVIEWED

Reviewer: codex

Independently accept the exact compact, constant-epsilon specification. Contract and all three source bindings match intake; BingShrinking and the canonical NearHomeomorphism definition match accepted CL-003. RelativeBing.lean correctly constructs h⁻¹ ∘ h′ in the forward direction. The reverse proof preserves agreement on arbitrary A through a closed condition, uses the correction k₀⁻¹ ∘ k fixing A, and obtains injectivity, surjectivity and the required uniform bound by the Baire argument. No hidden closedness, injectivity or nonemptiness assumption is needed; identity instances establish nonvacuity. Fact 7.2 correctly constructs q′ ∘ p′⁻¹ using uniform continuity on compact Y. The committed Freedman source supports the fixed-set specialization used in §8. General pairs, majorants, the full Corollary 7.1 and geometric/noncompact consumer bridges remain separate obligations. No forbidden shortcuts were found in the proof source. No files were modified. Fresh Lean compilation and transitive axiom/safety validation remain the orchestrator’s separate gates; inherited dependency objects were not rebuilt here.

Kernel gate: pending independent execution.

Author, peer, kernel and integration statuses are separate. Original Poincaré theorem remains incomplete.
