# DS-004-EMBEDDED-POLYGONAL-ARC

Owner: DeepSeek CLI worker3. Branch agent/deepseek-3.
Worktree: /Users/zeng/Lean4D-worktrees/deepseek-3.
Write scope: research/git_deepseek/DS-004-embedded-polygonal-arc/ and
coord/milestones/DS-004-EMBEDDED-POLYGONAL-ARC/.
State: READY for the independent generic constructor; final E4 consumer may
be developed against the exact source below but acceptance waits for its peer.
Proof/peer/integration SHA: null. Build/axiom check: NOT_RUN.

## Exact targets

1. In a real normed vector space, construct the actual path
`(Path.segment a z).trans (Path.segment z b)` and prove

```lean
{a z b : E} (haz : a ≠ z) (hzb : z ≠ b)
(hmeet : segment ℝ a z ∩ segment ℝ z b ⊆ {z}) :
∃ γ : Path a b, Function.Injective γ ∧
  Set.range γ = segment ℝ a z ∪ segment ℝ z b
```

Use the standard normed real vector-space hypotheses, with the actual
ambient topology. Also derive `Topology.IsClosedEmbedding γ` from compactness
of the unit interval and Hausdorffness; check the exact native API first.

2. Consume `Freedman4D.exists_vertex_avoiding_forbidden_segments` with its
UNCHANGED original U,u,v,a,b hypotheses to produce an actual injective
`γ : Path a b`, `Set.range γ ⊆ U`, and, for every original index i,
`Disjoint (Set.range γ) (segment ℝ (u i) (v i))`. Include the exact two-leg
image formula and closed embedding. Do not assume an already embedded path.
Actual geometric input source (read-only):
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds002_segment_repair/SegmentAvoidance.lean
SHA256 2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a,
proof commit ca5c997a80a931f44fae8ee629ecb382692d98ec.
It is author verified, independent review in progress; retain that distinction.
If needed copy it BYTE-FOR-BYTE into a reference subdirectory, compile the
copied source as a separate dependency, and audit both. No edits to its proofs.

## Provenance and reuse

This is a finite polygonal general-position step toward Lashof Aarhus 1970,
printed p.308 step7, not the whole proper-ray theorem. Native APIs:
`Path.segment`, `Path.range_segment`, `Path.segment_injective_of_ne`
(Mathlib/Analysis/Convex/PathConnected.lean), `Path.trans_range`.
The reference repository ALREADY proves the hard generic concatenation helper:
DifferentialGeometry.Topology.injective_trans, lines14–37 of
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/LoopSpace/InjectiveLoop.lean.
Reuse it or adapt precisely those 24 lines to Mathlib-only imports, preserving
Apache2 copyright and explicit attribution; do not claim it as a novel proof.
This small assembly is deliberately bounded; do not expand wrapper families.

## Acceptance and boundary

Official Lean4.35.0 actual fresh source and all owned declarations must pass
standard three axioms/safety audit. Use tools/lean_check.py. Include a true
nondegenerate forbidden segment test, distinct endpoints, exact image and
whole-obstacle disjointness. No sorry/admit/custom axioms, unsafe shortcuts,
source/definition weakening, toolchain changes, Git mutations or public push.
No other agent's writable directory may be edited. Write REPORT.md with exact
proved scope, dependencies, check results and remaining obstacle. A compact
closed embedded arc is NOT a proper infinite ray, locally flat chart, normal
tube, arbitrary protected-arc avoidance, or original theorem proof.

One bounded call: at most40 steps,20minutes,80000 output tokens. Stop and give
exact failure if stuck; no autonomous retry/model/account changes. Root commits
scoped results and assigns independent review. Next: geometric flatness and
locally finite proper infinite assembly require separate contracts.
