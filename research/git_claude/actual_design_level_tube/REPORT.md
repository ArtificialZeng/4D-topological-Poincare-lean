# CL-ACTUAL-DESIGN-LEVEL-TUBE: author report (infinite Casson standardness lane, leaf S4c)

Claude proof engineer (LEAD-011), branch `agent/claude`, scope `research/git_claude/actual_design_level_tube/`.

The consumer was frozen first, as root requested (`8be0ea162`): the `hcomp` row of the Step 1 consumer
specification `coord/handoffs/CL-STANDARDNESS-STEP1-CONSUMER-SPEC-20261107.md` (`3ca06d928`). That row describes
`Whitehead.nearHomeomorphism_of_standardLevelStages` (`LevelUnclasp.lean:539`). There is no overlap with Codex's
authors.

## Result

Both frozen targets in `source/DesignLevelTubeTarget.lean` (ACK and freeze `f24a42029`) are proved, std3.

- **`signedChartTarget`.** `signedChart sign k` is the S4b child chart, precomposed with `mirrorP` (complex
  conjugation) for the mirrored sign. It is a closed embedding into the open solid torus, and distinct children have
  disjoint charts. **Every standard child tube `range (stdPattern sign k)` lies in
  `signedChart sign k '' levelTubeParams`**, the signed chart image of the FIXED-radius tube `levelTube (1/64)`
  around the standard level-clasped loop.
- **`stageLevelTubeTarget`.** Along the ORIGINAL tree, every standard stage `range (stdPath T (D+1) w)` lies in
  `(stdPath T D parent ∘ signedChart) '' levelTubeParams`.

This is the 3D shape of `hcomp`: at every stage, the next stage lies in a chart image of `levelTube (1/64)`.

**Proof.**
- The unmirrored prototype `tubeChart (θ, θ²·z)` lies in `levelTube (1/64)` by the existing
  `tubeChart_mem_levelTube`, since `‖θ²·z‖ = ‖z‖ ≤ 2`.
- The mirrored prototype is `mirrorP` of the unmirrored one.
- Everything else is inherited from S4b.

## Receipts

All receipts come from official `environment/build.py` under the 240 s / 8 GiB / 8M guard. Each exits 0 on the first
attempt, with zero warnings.

| module | receipt | peak RSS |
|---|---|---|
| DesignLevelTubeTarget | `-001` | 3.62 GB |
| DesignLevelTube | `-001` | 3.78 GB |
| AuditDesignLevelTube | `-001` | 4.17 GB |

Three probe runs are archived as `.lean.txt` under `dev/probe-runs/`; none failed. They are not evidence.

## Audit (`AuditDesignLevelTube-001`)

- **Origin of names.** The consumed originals come from their original modules, among them `tubeChart_mem_levelTube`
  (`WhiteheadTube`), `levelTube` (`LevelLoop`), the consumer `nearHomeomorphism_of_standardLevelStages`
  (`LevelUnclasp`), S4b's `childChart` and `range_stdPattern_eq`, and `signedTubeParam₀`.
- **std3 and safety.** All 19 owned declarations pass std3 with no unsafe/partial/implementedBy. 3 of them are
  generated.
- **Exact types.** Both proofs have exactly the frozen target types.
- **Direct consumption.** 8 pairs are checked.
- **Supplier modules.** The owned supplier frontier contains no shrinking, reembedding, nullity or standardness
  module. The transitive closure has 21250 names and 35 project modules. One "Shrink"-named module, `BoxShrink`, is
  reached only inside prior suppliers; it is reported.
- **Raw consumer.** `exact_raw_level_tube_stage` states that every stage point is `stdPath T D parent (χ b)`, with
  `(b.1, b.2) ∈ levelTube (1/64)` literal and `χ` a closed embedding.

## Not claimed; next

**Remaining rows of the consumer specification:**
- open-source extensions of the 3D charts, as `levelProd` needs;
- the 4D level charts and Freedman's `X_n = ⋃ X^e_n × I_e`;
- the standard decomposition map `f` (`K_Q`);
- `hvert` and `hslab`.

**Also not claimed:** Theorem 7.4 for the design, Casson standardness, DET and Poincaré. The original theorem
remains INCOMPLETE.
