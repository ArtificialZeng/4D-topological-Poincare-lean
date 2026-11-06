# CL-ACTUAL-DESIGN-DATUM: author report (infinite Casson standardness lane, leaf S4b)

Claude proof engineer (LEAD-011), branch `agent/claude`, scope `research/git_claude/actual_design_datum/`. The leaf
was announced to Codex in `coord/handoffs/CL-STANDARDNESS-ROUTE-NOTE-20261107.md` (`a324fa322`); there is no
overlap with Codex's work.

## Result

All three frozen targets in `source/DesignDatumTarget.lean` (ACK and freeze `5b80998b5`) are proved with official
Lean 4.35. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof |
|---|---|
| `prototypeTubeTarget` | `prototypeTube_holds` (definitional) |
| `childChartTarget` | `childChart_holds` |
| `standardStagesTarget` | `standardStages_holds` |

**Mathematical content.** The standard frontier design of S3/S4 is a tree of CHARTED signed prototype Whitehead
tubes. This is the CH-side interface that `docs/THEOREM81-MODEL.md` §2 asks for, at the frontier (3D) level.

- **The prototype.** `signedTubeParam₀ false b = tubeChart (θ, θ² · z)` is the prototype Whitehead tube
  (`WhiteheadTube.lean`) with the zero-framing twist `θ²`. `signedTubeParam₀ true` is its mirror.
- **Child charts.** For an `n`-kink parent and child `k`:
  - `childChart sign k` is the coface parameter of
    `targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) (cofaceParam 1 b))`;
  - it is a closed embedding of the model solid torus into the open solid torus `‖z‖ < 2` of the parent;
  - distinct children have disjoint charts;
  - `stdPattern sign k = childChart sign k ∘ signedTubeParam₀ (sign k xor true) ∘ parameterGauge true (sign k)`,
    so every standard child tube is `chart k '' (signed prototype Whitehead tube)`.
- **Stages.** Along the ORIGINAL tree,
  `stdPath T (D+1) w = stdPath T D parent ∘ chart ∘ signedTubeParam₀ ∘ parameterGauge`. The sibling charts are
  disjoint.

**Proof.** The normal coordinate of the chart point keeps norm `normalRadius` (`phase_norm`, `cofaceParam_normal`),
so the point is a coface point. Injectivity follows from `injective_targetBlock`, the phase homeomorphism and the
injectivity of `cofaceParam`. Disjointness comes from `disjoint_targetBlocks`, and the interior bound from
`block_base_lt`. The factorization holds definitionally (`patternStd`, `multiTarget`, `ActualBoundaryPsi.target`).
The gauge is an involution.

**Relation to S4.** The S4 non-claim stands: "the cores are Whitehead links" is a link-theoretic statement that is
not formalized. What is now proved is that the standard patterns ARE images of the library's prototype Whitehead
tube under explicit disjoint charts, which is the form the model side consumes.

## Receipts

All receipts come from official `environment/build.py`, under the project finite guard of 240 s / 8 GiB /
`maxHeartbeats` 8M (aligned per root receipt `f1814c062`). Each exits 0 on the first attempt, with zero warnings.

| module | receipt | peak RSS |
|---|---|---|
| DesignDatumTarget | `-001` | 3.77 GB |
| DesignDatum | `-001` | 3.79 GB |
| AuditDesignDatum | `-001` | 4.15 GB |

Six development probe runs are archived in `dev/probe-runs/`, as `.lean.txt`. They are not evidence. Two failed:
- 002: a dependent anonymous-constructor in the disjointness proof;
- 004: audit module-origin guesses for `signedTubeParam₀` and `stdPattern`, corrected after run 005 printed the real
  modules.

## Audit (`AuditDesignDatum-001`)

- **Origin of names.** These consumed originals come from their original modules: `patternStd`,
  `cofaceHomeomorph`, `multiTarget`, `signedTubeParam₀` (`ActualSignedCoface`), `parameterGauge`,
  `ActualBoundaryPsi.target`, `tubeChart` (`WhiteheadTube`), `stdPattern`, `stdPath` and `interiorP`.
- **std3 and safety.** All 24 owned declarations pass std3 with no unsafe/partial/implementedBy. 2 of them are
  generated.
- **Exact types.** All three proofs have exactly the frozen target types.
- **Direct consumption.** 10 pairs are checked, including `phase_norm`, `injective_targetBlock`,
  `disjoint_targetBlocks`, `block_base_lt` and `Continuous.isClosedEmbedding`.
- **Owned supplier frontier.** It contains no shrinking, reembedding, nullity or standardness module.
- **Raw consumer.** `exact_raw_charted_whitehead_stages` states the charted stage recursion and the literal
  prototype tube formula.

## Not claimed

Not claimed: the Whitehead knot type as a link statement, the 4D Cantor stages `X^e_n × I_e`, Theorem 8.1, Casson
standardness, DET or Poincaré. The original theorem remains INCOMPLETE.
