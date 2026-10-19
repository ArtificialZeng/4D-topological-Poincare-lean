# Bounded radial-selection consultation

Read-only consultation; no author source, Git, cache or existing evidence changed. This is not a fresh kernel or frozen-author acceptance. Reviewed draft: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/countable_radial_selection/sources/CountableRadialSelection.lean`, SHA256 `222f8a5e58df0af67028fa107388a3d688fc2f849e40468d3b273828351e6bd6`, 96 lines. The root author is still finalizing its compile, so this hash identifies only the inspected snapshot.

The existing accepted `Freedman4D.exists_mem_open_forall_notMem_finset` is at `research/git_codex/deepseek_ds002_segment_repair/SegmentAvoidance.lean:108`; its pair-span dimension estimate is line45 and empty-interior producer line61. The current root proof actually consumes these, without assuming q or any noncollinearity certificate. Including 0 in the finite forbidden index set avoids affineSpan{0,0} and supplies q≠0 even at n=0.

The root draft's Nat.rec on total functions with Function.update is semantically sound: f(n+1) updates exactly index n, and hpast proves f n i=q i for every i<n. The choice condition for stage j therefore uses the exact already selected q i, rather than a different or future configuration. Every q n retains membership in the ORIGINAL U n. No finite bound or common neighborhood is silently introduced.

The scalar argument is also correct: from a•p=b•q and b≠0, applying b⁻¹ scalar multiplication yields q=(b⁻¹*a)•p. That scalar multiple lies in the actual affineSpan{0,p} by its affine closure through 0. Existing direct shortcut: `smul_vsub_vadd_mem_affineSpan_pair (b⁻¹*a) (0:E4) p`, Mathlib `LinearAlgebra/AffineSpace/AffineSubspace/Basic.lean:397`; simplification gives precisely the required membership. The root's direct `.smul_vsub_vadd_mem` implementation expresses the same argument. Reversing the equality for j<i correctly handles both disjointness orientations.

No mathematical blocker was found in this snapshot. No new implementation or duplicate root proof was authored or compiled by the consultant.

A precise downstream boundary: the output sets {t•q_i | t>0} are whole positive rays without 0. An infinite such family cannot be locally finite at0 in E4, whatever the norms of q_i, since every neighborhood of0 meets every ray. The proved pairwise-disjointness statement is correct. A later local-finiteness theorem must concern stems truncated AWAY from0 (for example scalar parameter t≥1 or a concrete escaping norm lower bound), not these entire positive rays. The draft does not itself claim local finiteness.

Before the root selected Nat.rec, source lookup also found the established alternatives `Nat.strongRec`, `Nat.strongRec_eq` (actual use in Mathlib `Topology/EMetricSpace/Paracompact.lean:70–78`), and `Nat.strongRecOn_eq` (actual use in `Data/Set/Finite/Basic.lean:770`). No new reference module or separate recursion machinery is needed; research stopped when the root's simpler implementation became available.
