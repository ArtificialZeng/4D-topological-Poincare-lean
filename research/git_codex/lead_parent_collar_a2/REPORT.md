# LEAD-CX-PCOLL-A2 continuation 2 — compiled partial construction

Date: 2026-11-13. Lead: Claude. **The requested one-hypothesis A2 implication is not proved.** Original `poincare_4d_topological` is INCOMPLETE.

All new official builds passed after successful probes. No excluded module was edited or rebuilt. The accepted Profile/Formula/Width/Junction/Transition source bytes remain unchanged. Previous terminal artifacts are preserved under `continuation_history/before_continuation2_*` and earlier initial snapshots.

## Exact theorem status

Requested and still **undeclared/unproved**:

```lean
Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junctionUniform :
  junctionUniformTarget → pcollA2TargetR2
```

The exact compiled conditional reduction is:

```lean
Poincare4D.ParentCollarLead.PCA2.pcollA2TargetR2_of_junctionUniform_and_assembly
  (hJ : junctionUniformTarget)
  (hA : Poincare4D.ParentCollarLead.PCA2.UniformAssemblyAvailable) :
  pcollA2TargetR2
```

**Both hypotheses are explicit.** `hA` is new, UNPROVED, and is not an accepted input. It demands actual cone membership and the six `ResidualGeometry` fields: global injectivity modulo integers, phase-window open embedding into the block, boundary equivalence, off-tube separation, off-outer separation, and both directions of canonical negative-depth compatibility. It quantifies over every prepared data set with the stated outside-width bounds, which is stronger than the existence needed for A2. No satisfiability/nonvacuity theorem for this assembly assumption is claimed. This conditional reduction is not a solution of the requested implication.

## Module statuses and official exits

All entries below are official receipt codes; probes are diagnostic only. Each module has ≤300 lines, and no module uses more than two of its three official attempts in this continuation.

| Module | Status | Attempt: official exit | Lines |
| --- | --- | --- | --- |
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

Latest successful receipts match exact current source bytes. Earlier successful revisions of Separation and Main are preserved with their original snapshots and superseded by 002. No watchdog kills.

## Uniform statement freeze

`source/PCA2JunctionUniform.lean` contains `junctionUniformTarget`, with one η₀ and c for both junctions. Its analytic body is mechanically compared with the frozen original: the negative/j/ρ quantifier is split and `∀ j : Bool` is placed inside the existential after the η₀/c bounds; all profile conditions and four analytic conclusions are unchanged. Comparison returned true.

`STATEMENT_FREEZE_A2.sha256` records the exact compiled module bytes. Every new cumulative audit checks this manifest as well as the accepted input manifests. The frozen module proves exactly:

```lean
pcollA3JunctionTargetR2_of_junctionUniform :
  junctionUniformTarget → pcollA3JunctionTargetR2
```

The uniform target is a hypothesis here, not asserted as an axiom or independently proved.

## What the coordinate and map modules actually prove

`PCA2Coords2` repairs the excluded Coords proof in a fresh module. It proves the actual tube radius is <1/16, constructs the attaching-torus point without fallback, proves radial cross membership, controls the negative-sign regularized base, proves longitudinal margin bounds from the pinned interval, and proves `parent_local_mem` for both signs from a profile, δ>0, η>0, η≤1/32, δ+ε≤1/16, ε+κ≤η, parent-domain membership and η≤Re x≤1/2−η. It also proves actual outside membership on the closed outside arc with explicit transverse-width and depth bounds.

`disk_mem_of_polar` proves port-disk membership from the three scalar inequalities:

- normalRadius < `(jPolarR2 ...).1.re`;
- `(jPolarR2 ...).1.re < 1/2`;
- `|(jPolarR2 ...).1.im| ≤ normalRadius`.

A producer of these inequalities on all required parent cone points remains open. No fallback point conceals their absence.

`PCA2UniformData.prepare_uniform` assumes exactly the uniform target and the numerical conditions 0<δ<ρ<1/16 and ε₀>0. It obtains one η, one common profile, κ/η<1/8, ε+κ≤η, and both full-box analytic certificates at that same η. There is no map-dependent minimum-scale transport.

`PCA2Main.prepare_uniform_tube` specializes this to every actual tube, and chooses an extended radius and width fitting the outside strip. Its hypotheses are only the uniform target, sign/k and ε₀>0. The chosen ε is ≤ε₀ and δ+ε<ρ<outsideWidth, with ρ<1/16. Thus all scalar local/outside inputs have a producer. The selected η is only certified ≤1/32; the review's auxiliary negative-sign η<0.009 bound has NOT been supplied. It must be addressed if the remaining geometric proof uses that regime; η was not silently shrunk.

`PCA2Separation.PieceParameters` (actual namespace `PCA2.PieceParameters`) keeps actual cone membership as an explicit field. Given these parameters, `pieceMap` has no membership-failure branch on the parent domain. Its additional total-extension branch is used only outside that domain. This module proves:

- periodicity for every q;
- the exact original attaching trace on the closed disk at depth zero;
- the pinned local formula;
- the pinned cone formula, including the local endpoints;
- the pinned outside formula on [1/2,1], including both endpoint identifications.

Endpoint proofs use exact outside polar coordinates and `cdisk_out`; no quotient equality is assumed. Global separation is not proved despite the allocation/module name.

## Embedding and smoothness limits

`PCA2Embedding.uniform_neg_chart` proves that the actual common-scale polar cone on `jBoxR2 ∩ {Im x<0}` is an open embedding into the polar ambient space and has a single smooth inverse on its image. It uses the accepted inverse-function theorem and uniform analytic certificates.

`uniform_junction_ambient_local` gives an ambient open partial homeomorphism near every admissible parent-side point of the open regularized junction box, including its depth-zero extended-annulus points. Depth-zero closed-core points are excluded from that regularized box. Neither theorem establishes the requested relative block embedding on complete phase windows or the closed core.

`PCA2Smooth` proves the true-depth radial/angle map smooth away from zero depth, `toCollar` smooth, and the actual corrected local polar formula smooth at every negative-depth point of norm <1/16, hence on all actual negative model windows satisfying δ+ε≤1/16. This is a derived smoothness result for `collarRealR`; it is not yet both-direction compatibility of `pieceMap` with every canonical block chart.

## Conditional assembly and the exact block

`PCA2Main.ResidualGeometry` names precisely the six remaining global fields for the explicit piecewise map. `collar_of_residual` constructs an actual ParentCollarR2 from PieceParameters, ε<δ, and a proof of those six fields. It uses the now-proved periodic/trace/local/outside/cone formulas. The conditional A2 reduction above obtains quantitative data from the uniform target and obtains the remaining geometry only from its explicit `hA` assumption.

Diagnostic probes preserve the actual unsuccessful attempts:

- `dev/probe/runs/031-PCA2ConeFromUniform/log.txt`: applying port-disk membership leaves the three polar inequalities above.
- `dev/probe/runs/032-PCA2AssemblyAttempt/log.txt`: initial exact-target assembly attempt.
- `dev/probe/runs/039-PCA2AssemblyAttempt/log.txt`: after all formula fields were supplied, the three polar inequalities and the six residual global fields remain unsolved.

All diagnostic failures have exit 1; they are not official evidence or proofs. No holes are imported into any compiled module, and the exact requested theorem has not been declared with extra assumptions disguised in its type.

## Throwing audit

Latest `build/PCA2MainAudit-001.json`: official exit 0. Its probe was run 038, exit 0. It enumerates every owned declaration (including private/generated declarations) in twelve compiled mathematical modules, checks disallowed declaration mechanisms, traverses the full transitive constant closure, validates all source freeze manifests, and type-checks the explicit conditional result with both hypotheses.

```
PCA2MainAudit_PARTIAL_PASS modules=12 owned=211 theorems=142 closure=43249
axioms=[propext, Quot.sound, Classical.choice]
REQUESTED_ONE_HYPOTHESIS_A2_TARGET_UNPROVED
```

The 142 count includes generated theorems. Excluded `PCA2Candidate` and `PCA2Coords` are not imported; both still match the failed 003 source hashes. The audit explicitly checks that the requested one-hypothesis target declaration is absent. It is a partial proof-closure audit, not a claim of A2 completion.

## Boundaries and continuation

All writes remained inside the assigned scope. No network, agents, Git mutations, installations, toolchain/environment/configuration edits or dependency rebuilds occurred. Every Lean invocation used the authorized probe/build wrapper. `STATEMENT_FREEZE_A2.sha256`, `CONTINUATION2_PROVENANCE.json` and `CONTINUATION2_DELIVERABLES.sha256` record exact artifacts and receipts.

The run stops on the remaining mathematical assembly obligations, not on an exhausted new module budget or a syntax error. No questions or approval requests are pending. Next proof work must produce cone membership and the six residual global properties; local analytic open embeddings and local smoothness do not supply these by themselves. The original topological Poincare theorem remains incomplete.
