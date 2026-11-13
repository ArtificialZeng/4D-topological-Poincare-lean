# HANDOFF — LEAD-CX-PCOLL-A2 continuation 2

**PARTIAL / mathematical assembly still blocked.** Claude leads. All new modules below officially compile after successful probes. No requested one-hypothesis A2 theorem is proved. Original `poincare_4d_topological` remains INCOMPLETE.

## Module status and official exits

| `PCA2JunctionUniform` | DONE: frozen uniform statement and forgetting implication | 001: 0 | 25 |
| `PCA2Coords2` | COMPILED PARTIAL: local/outside membership; actual cone bounds still inputs | 001: 0 | 209 |
| `PCA2UniformData` | DONE: common-scale analytic/profile preparation | 001: 0 | 42 |
| `PCA2Separation` | COMPILED PARTIAL: map, periodicity, trace, all pinned formulas; global separation open | 001: 0, 002: 0 | 226 |
| `PCA2Embedding` | COMPILED PARTIAL: polar negative-box embedding and ambient local inverses; block embeddings open | 001: 0 | 65 |
| `PCA2Smooth` | COMPILED PARTIAL: actual local polar smoothness; canonical compatibility open | 001: 0 | 57 |
| `PCA2Main` | COMPILED CONDITIONAL REDUCTION: extra unproved assembly assumption | 001: 0, 002: 0 | 130 |
| `PCA2UniformAudit` | PASS: cumulative throwing audit | 001: 0 | 73 |
| `PCA2Coords2Audit` | PASS: cumulative throwing audit | 001: 0 | 74 |
| `PCA2UniformDataAudit` | PASS: cumulative throwing audit | 001: 0 | 75 |
| `PCA2SeparationAudit` | PASS: cumulative throwing audit | 001: 0, 002: 0 | 76 |
| `PCA2EmbeddingAudit` | PASS: cumulative throwing audit | 001: 0 | 77 |
| `PCA2SmoothAudit` | PASS: cumulative throwing audit | 001: 0 | 78 |
| `PCA2MainAudit` | PASS: cumulative throwing audit | 001: 0 | 89 |

Excluded Candidate and Coords remain byte-identical to failed 003 sources and were not rebuilt. Accepted Profile/Formula/Width/Junction/Transition sources were not edited/rebuilt. Earlier reports/handoffs are preserved under continuation_history/.

## Frozen statement and exact final theorem

`PCA2JunctionUniform` is frozen by `STATEMENT_FREEZE_A2.sha256`. The body matches frozen A3 verbatim except for one common η₀/c and `∀ j` inside that existential. The forgetting implication to pcollA3JunctionTargetR2 is proved.

Requested and still **UNPROVED/UNDECLARED**:
`Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junctionUniform : junctionUniformTarget → pcollA2TargetR2`.

Compiled conditional theorem, with its entire hypothesis list:

```lean
Poincare4D.ParentCollarLead.PCA2.pcollA2TargetR2_of_junctionUniform_and_assembly
  (hJ : junctionUniformTarget)
  (hA : Poincare4D.ParentCollarLead.PCA2.UniformAssemblyAvailable) :
  pcollA2TargetR2
```

hA is **not proved, not accepted, and not asserted as an axiom**. It asks for cone membership plus the six residual geometric fields for every prepared parameter set satisfying the stated outside bounds. This is a strong remaining assumption; satisfiability/nonvacuity has not been established. Do not count the conditional theorem as A2 completion.

## Ready proof components

- Coords2: full actual local membership for both signs on the pinned local interval, actual outside membership with explicit strip bounds, and polar-to-port-disk membership reduction.
- UniformData/Main.prepare_uniform_tube: one η/profile valid for both analytic junction certificates, all scalar collar constraints and an outside-strip width. κ/η<1/8 is proved. η<0.009 for the negative-sign reviewed regime is not supplied; no hidden shrinking occurred.
- Separation: explicit pieceMap from PieceParameters; periodicity, exact attaching trace, and ALL pinned local/cone/outside formulas including endpoints. Cone membership remains a field of PieceParameters; no membership-failure fallback is used on the parent domain.
- Embedding: actual open embedding/smooth inverse of negative-depth polar cones; ambient local inverse at admissible depth-zero annulus points. Complete phase-window embedding into the block, including the closed core, is still open.
- Smooth: actual corrected local polar formula is smooth at negative depth. Canonical block-chart compatibility in both directions remains open.
- Main.collar_of_residual: an actual ParentCollarR2 constructor if cone membership and the six residual properties are supplied.

## Exact remaining work

1. Prove the three scalar polar inequalities for the actual jPolarR2 on the required parent cone pieces. Current PieceParameters.cone_mem quantifies all parent cone points (slightly stronger than the positive-regularized-depth pinned formula); this assumption has no producer.
2. Prove ResidualGeometry for the explicit pieceMap: inj, emb, boundary, off_tubes, off_outer, smooth_neg. Do not substitute analytic polar embedding for a relative block embedding, or local smoothness for canonical inverse compatibility.
3. Remove hA from the conditional A2 reduction and prove the exact requested one-hypothesis theorem.

Failed diagnostic goal evidence: runs 031, 032, and latest 039-PCA2AssemblyAttempt (exit 1). Latest attempt closes the formula fields and leaves exactly the polar bounds and the six residual fields. These are diagnostics only; no failed probe or residual goal is imported into accepted proof modules.

## Audit and receipts

Final cumulative throwing audit `PCA2MainAudit` 001 exit 0 (probe 038 exit 0): twelve mathematical modules; 211 owned declarations; 142 theorems including generated ones; closure 43249; only propext/Classical.choice/Quot.sound. It explicitly logs `REQUESTED_ONE_HYPOTHESIS_A2_TARGET_UNPROVED`. All latest source hashes match official receipts. No watchdog kills; all new modules ≤300 lines; all official builds in this continuation exit 0.

See REPORT.md for exact statements, limitations and every receipt; CONTINUATION2_PROVENANCE.json for machine-readable hashes. This handoff stops at the mathematical block, not at a fresh strike cap. No questions pending. All work stayed in scope with no network, agents, Git mutations, installs, dependency rebuilds or environment edits.
