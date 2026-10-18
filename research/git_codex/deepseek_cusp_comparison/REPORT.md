# DS009 committed cusp comparison

This bounded read-only review uses DeepSeek proof `7ab4888ef3721e53bf42b4f4b8334951cc3dbe51`, handoff `9135ecd3`, and reconciliation `df14f666`. The complete 326-line source has SHA256 `946ace20164936fe5a24feb1d02c2ca5409ca5c17f85e81573f21796e57aa2d9`, exactly matching its committed author receipt. No build was run, no Git/cache/registry state or other worktree file was changed, and active untracked `GeneralCusp.lean` and the modified live environment were excluded. This is a semantic comparison, not a fresh kernel acceptance or integration decision.

Both proofs construct the square-root radial cusp with height `c + λ exp(s) + ‖z‖²`, for arbitrary `λ > 0` and continuous everywhere-positive width `w`. Their E3 conclusions coincide:

| Actual conclusion | DeepSeek source line | Accepted CX009 source line |
|---|---:|---:|
| Full-map open embedding | 235 | 71 |
| Properness on the entire `s ≥ 0` closed halfspace | 251 | 123 |
| Strict height / transverse width bounds | 45 / 50 | 132 |
| Exact center value at `(1,0)` | 61 | 147 |

The full source was read. DeepSeek constructs a logarithmic inverse of its height shear on the actual open range, then composes the radial embedding and width homeomorphism. Its direct properness proof bounds both longitudinal and unbounded transverse coordinates in each compact target preimage. No desired chart, proper map, image equality, bounded transverse domain, or uniform positive lower bound on `w` is supplied as a hypothesis. This is substantive independent DeepSeek proof work.

No stronger terminal result than accepted CX009 was found. CX009 already proves openness and bounds for a general real normed transverse space, properness in finite dimension, and an explicit E3 bundle (`cusp_E3`, line 152). Its source SHA `0518de07f4d814a6a92e9c9c4152a856a7cb755fdb2db32f578762a824b027b5` was matched to the actual accepted receipt during this comparison. Proof `37131dd3a26770c901e50756acda07e544dc4d8c`, independent peer `3c5afb3cbe0c6677b6ff4b35ae86402f24071ede`, and integration acceptance `6ae6d9d3203ef49dca89b1f6d7366fcdae2c28fa` remain prior completed evidence. This review adds no compiled equality theorem between the two map definitions.

The committed DeepSeek receipt is `AUTHOR_KERNEL_PASS_PENDING_PEER`, official Lean 4.35.0, compile exit 0, 38 native-owned declarations (10 internal, 0 private), 4,853 loader records, and axiom-reader exit 0. Its stored reader uses actual module ownership, includes internal/generated names, and rejects axioms, unsafe/partial declarations, `implemented_by`, and transitive axioms outside `propext`, `Classical.choice`, and `Quot.sound`. Counts were cross-checked against the stored log; the reviewer did not reexecute it.

The handoffs' **“zero diagnostics” is inaccurate**: the actual receipt has one deprecation warning at line 163:15, `Set.mem_setOf_eq`. This is not a mathematical failure. The driver explicitly provides **no dependency cache hash lock**. A named paired bank does not itself establish that all actual selected source/object/companion bindings were checked. Committed source and logs are hash-bound here; live objects and old dependencies were not independently rehashed or rebuilt. Do not upgrade this author receipt to fresh independent acceptance.

Credit DeepSeek for this independent E3 proof, and retain Codex's earlier accepted CX009 proof and review. The successful later DeepSeek delivery corrects a stale “no source” task description; it does not erase the earlier observed runtime ceiling or create a second distinct mathematical milestone. Neither local result alone constructs a locally finite disjoint ray/tube family, general relative Lashof B/S2, or four-dimensional Poincaré. No later unreviewed commits are covered.
