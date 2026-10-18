# DS-003: concrete normal shrinking proof and bounded retry

The first isolated dsh run ended at its40-step limit after285.66seconds, exit130; it did not produce an accepted proof. WIP was preserved. One explicitly bounded follow-up was launched in the same isolated worktree after confirming termination, with this mathematical construction. This is not an automatic retry loop or a claim of correctness before Lean/peer verification.

Given the contract's original locally finite closed disjoint S_i and open W_i:

1. Obtain locally finite open Z_i containing S_i using the genuine DS-001 `exists_locallyFinite_open_superset` proof (source/provenance must be retained if copied).
2. R_i=union of the S_j for j≠i is closed by restricted local finiteness. Normal shrinking gives open A_i with S_i⊆A_i and closure(A_i)⊆Z_i∩W_i∩R_iᶜ. The families A_i and closure(A_i) are locally finite.
3. Put B_i=A_i minus the union of closure(A_j), j≠i. These are open. Every S_i lies in B_i, since each other closure(A_j) avoids S_i. The B_i are pairwise disjoint.
4. Shrink again: S_i⊆U_i⊆closure(U_i)⊆B_i. The closures of U_i are disjoint, subordinate to W_i, and U is locally finite by U_i⊆Z_i.

No partition of unity, countability restriction, or assumed disjoint neighborhoods is needed. Prove the exact all-index contract and an arbitrary closed-embedding-image consumer. This only supplies corridors around already disjoint closed rays; it proves neither their local flatness nor normal tube triviality.

Runtime paths (local, not mathematical receipts): common .git/proof-orchestrator/dsh-workers/DS003-run-001 and DS003-run-002. Model route unchanged deepseek-official/deepseek-flash/max, per-request24000output, at most40steps/20minutes/80000 observed output per run. Only own worktree/scope writable. Later fresh/kernel/peer receipts supersede process completion, which alone proves nothing.
