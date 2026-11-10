# LEAD-CX-HOLE-C report

Status: **PARTIAL**. Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_hole_c`.

The frozen `Poincare4D.IdealDesign.idealHoleCTarget` is **not proved**. No declaration named `idealHoleC_holds` was introduced. `source/IdealHoleC.lean` contains the conditional theorem `holeC_pair_of_levelCriterion`, whose explicit remaining hypothesis is `HoleCLevelCriterion a (qc '' holeSet e p)`. That hypothesis contains all six geometric obligations of the level criterion. It has no producer here.

The exact gate `AuditIdealHoleC-001` exits 1 with:

```text
Missing exact proof Poincare4D.IdealDesign.idealHoleC_holds; conditional infrastructure is insufficient
```

The original four-dimensional Poincaré theorem, Step 3, and (C′) remain INCOMPLETE.

## Proved infrastructure

- `HoleCWindows`: exact preimages of the lower, middle, upper, and full closed windows under `plFun`; existence of a level with the middle-window equivalence; the absolute slope bound. Strictly increasing node assumptions are retained.
- `HoleCQuotient`: the singleton locus is open; its C relation classes are singleton; positive rays away from ratio 1 lie in it under the cone/disk bounds; the ambient inclusion chart and quotient chart exist. `exists_holeCFactor` supplies the continuous surjective factor and the hole-image identity. The C hole image is closed.
- `HoleCModel`: the shifted model index system is a genuine `IsPieceSystem`; every tube descends from a nonempty first-depth path and obeys the single common norm margin. The all-depth model relation is equivalent to the all-stage relation on the selected face.
- `HoleCContinuity`: the ray parametrization maps into `coreK` also at ratio zero; its composition with any continuous core map is uniformly continuous on the compact ray window. A single ratio modulus is extracted.
- `HoleCSmallness`: using `pieceSmall_holds`, deep model tubes have small images uniformly over `[0,L]` in the model quotient, and small images at ratio 1 in the C quotient. The apex lies in the disk, including the required equality of its quotient values.
- `HoleCGeometry`: injectivity of the C parametrization on the singleton locus; face/norm bounds for charted unit tori; existence and formula of a single quotient level chart for a supplied admissible window. This does not assemble a simultaneous family.
- `HoleCFibres`: a pair separated by `qc` and identified by `qm` is a radial pair at a ratio different from 1; the entire factor fibre through a radial point outside the disk is exactly its same-ratio face class.
- `HoleCFrontier`: strict inward rays lie in the ambient interior of the closed hole; open singleton fibres transfer interior membership to the C hole image; outward rays outside the disk cannot enter that image.
- `HoleCIndex`: the proposed face/side/tube/step index set is finite.
- `IdealHoleC`: `holeC_pair_of_levelCriterion` applies the actual `Poincare4D.RelLevelStages.relLevelPair_holds` and obtains the required homeomorphism of pairs once the six-obligation hypothesis is supplied. This is a conditional reduction only.

`AuditHoleCInfrastructure-001` exits 0. Its enumeration through `env.header.moduleData[i]!.constNames` checked 108 constants across the 11 mathematical modules (including the unchanged lead-supplied `HoleCharts`), rejected axiom declarations and unsafe/partial/implementedBy constants, and allowed only `propext`, `Classical.choice`, `Quot.sound` in axiom closures. It checked the frozen target's module and verified the actual dependencies on `relLevelPair_holds`, `pieceSmall_holds`, `branchWh_holds`, `compactQuotient_holds`, and `quotientChart_holds`. This audit establishes infrastructure safety, not the frozen target.

## Remaining proof obligations

1. Choose the common `Λ₀`, intermediate `Λ`, and the two concrete `plH` windows from the cone/disk margins and the two moduli; prove all their numerical bounds simultaneously.
2. Instantiate the finite index type as `Fin n` and build the chart family at one common deep level. Single-chart existence and finiteness are available separately.
3. Prove simultaneous pairwise disjointness using face/ratio separation, disjoint model tubes, and the first-step port separation.
4. Combine the interior/outward lemmas into disjointness of every charted torus from the frontier.
5. Supply the vertical and slab estimates for the common `s`.
6. Prove the three alternatives for every nontrivial factor fibre: central level-tube inclusion; collar smallness; or avoidance of all charts plus small diameter. The radial-fibre description is available but these chart and metric estimates are not assembled.
7. Produce `HoleCLevelCriterion` from these facts, remove the conditional hypothesis, define `idealHoleC_holds` with the exact frozen type, and make the exact gate pass.

## Official receipts

All listed receipts match the final source bytes; snapshot, log, environment, and successful object digests were rechecked. No watchdog kill occurred. `HoleCharts-001` was supplied before this run and was not rebuilt. All other receipts below were generated in this run.

| Receipt | Exit | Source SHA-256 |
|---|---:|---|
| [AuditHoleCInfrastructure-001.json](build/AuditHoleCInfrastructure-001.json) | 0 | `5ef4a719d68eefe49b03a0d886bc8db49496d033bc441be5903d1686415c4b7d` |
| [AuditIdealHoleC-001.json](build/AuditIdealHoleC-001.json) | 1 | `c2ac376a9b448e305e5bf0d1d5fe76f9b38d0195127c6d76dda384bcdb420b51` |
| [HoleCContinuity-001.json](build/HoleCContinuity-001.json) | 0 | `64fa2f6ad6632fbe808ddc23e846a206015da7adefed006e929694def77f7b4b` |
| [HoleCFibres-001.json](build/HoleCFibres-001.json) | 0 | `c1a26ad6877b776ee2ac1a42cc301201e113196a156c181e2206cf39ac62b919` |
| [HoleCFrontier-001.json](build/HoleCFrontier-001.json) | 0 | `433e1132cfdafbc6d93177b0b55bbe81bc6f7963341acefa66bd1e7d11c87c2c` |
| [HoleCGeometry-001.json](build/HoleCGeometry-001.json) | 0 | `083ca722040d5e051736d7011ae9a847af2564bea96bc467ca726288b712b769` |
| [HoleCIndex-001.json](build/HoleCIndex-001.json) | 0 | `ed741b0c42cce6e2a14c9f8d77ef30680f696e2b5c0f37d3312d0f8283ea8760` |
| [HoleCModel-001.json](build/HoleCModel-001.json) | 0 | `b65dc01e201c2f1c97a5a7d841c61e67f09441a14ee1b0b27bc87adebb172150` |
| [HoleCQuotient-001.json](build/HoleCQuotient-001.json) | 0 | `30f08cc21ab48cacf8e0f66715e99462410ee5ce2a32ad39200ba77ccafe01c7` |
| [HoleCSmallness-001.json](build/HoleCSmallness-001.json) | 0 | `06ff52072c185893516e11d78b1c6f8bad03d931fb813c6a1e08a32c1c5761f6` |
| [HoleCWindows-001.json](build/HoleCWindows-001.json) | 0 | `d6c9c688753eec99db7d061959ede460574be7006befcdeee6188a6928204f23` |
| [HoleCharts-001.json](build/HoleCharts-001.json) | 0 | `6709ed96d7a16df34eeade9a536af7ab600c90fc21b0eb29866c7d36342cb643` |
| [IdealHoleC-001.json](build/IdealHoleC-001.json) | 0 | `6e83d2ca40de0bd6638af8db0166399e4d6ae9d6dbca2daf3d1ca204bcf5e0c5` |

## Probe archive and every failed compile

Probes are iteration records, not official evidence. Run 001 was supplied. Each directory preserves source and complete log. No probe was killed.

| Run | Exit | Failure diagnosis |
|---|---:|---|
| [001-Imp](dev/probe/runs/001-Imp/log.txt) | 0 | Pass. |
| [002-HoleCQuotient](dev/probe/runs/002-HoleCQuotient/log.txt) | 1 | Unknown continuousOn_id.subtype_mk and isCompact_coreK.isCompact_preimage. Fixed using continuity of the domain restriction and CompactSpace on the core subtype. |
| [003-HoleCQuotient](dev/probe/runs/003-HoleCQuotient/log.txt) | 0 | Pass. |
| [004-HoleCWindows](dev/probe/runs/004-HoleCWindows/log.txt) | 0 | Pass. |
| [005-HoleCModel](dev/probe/runs/005-HoleCModel/log.txt) | 1 | Named argument a was bound to Iff.mp rather than the membership variable in disjoint_left. Fixed by giving two explicit membership proofs. |
| [006-HoleCModel](dev/probe/runs/006-HoleCModel/log.txt) | 0 | Pass. |
| [007-HoleCContinuity](dev/probe/runs/007-HoleCContinuity/log.txt) | 1 | The Heine–Cantor API is IsCompact.uniformContinuousOn_of_continuous. Corrected the field name. |
| [008-HoleCContinuity](dev/probe/runs/008-HoleCContinuity/log.txt) | 1 | Polymorphic max_eq_left (abs_nonneg _) could not elaborate inside simp only. Split simplification and supplied the concrete real argument. |
| [009-HoleCSmallness](dev/probe/runs/009-HoleCSmallness/log.txt) | 1 | Dependent probe launched before HoleCContinuity.olean existed. Subsequent attempts waited for that dependency; this failed probe is counted. |
| [010-HoleCContinuity](dev/probe/runs/010-HoleCContinuity/log.txt) | 0 | Pass. |
| [011-HoleCSmallness](dev/probe/runs/011-HoleCSmallness/log.txt) | 1 | ContinuousOn.comp received the inner function as g instead of f, and p was not inferable in two core-membership facts. Made both explicit. |
| [012-HoleCSmallness](dev/probe/runs/012-HoleCSmallness/log.txt) | 1 | A cast along 0 = l.val had an ambiguous motive. Rewrote the real ratio to zero explicitly. |
| [013-HoleCSmallness](dev/probe/runs/013-HoleCSmallness/log.txt) | 0 | Pass. |
| [014-IdealHoleC](dev/probe/runs/014-IdealHoleC/log.txt) | 0 | Pass. |
| [015-HoleCGeometry](dev/probe/runs/015-HoleCGeometry/log.txt) | 1 | A rewrite could not see an application under Set.preimage membership. Used change to expose the application. |
| [016-HoleCGeometry](dev/probe/runs/016-HoleCGeometry/log.txt) | 0 | Pass. |
| [017-HoleCFibres](dev/probe/runs/017-HoleCFibres/log.txt) | 0 | Pass. |
| [018-HoleCFrontier](dev/probe/runs/018-HoleCFrontier/log.txt) | 1 | Ambient/subtype interior membership was inferred at the wrong type, and a cast involved a subtype coercion. Added explicit ambient statements. |
| [019-HoleCFrontier](dev/probe/runs/019-HoleCFrontier/log.txt) | 0 | Pass. |
| [020-HoleCIndex](dev/probe/runs/020-HoleCIndex/log.txt) | 0 | Pass. |
| [021-AuditHoleCInfrastructure](dev/probe/runs/021-AuditHoleCInfrastructure/log.txt) | 0 | Pass. |

There were nine failed probes and one failed official build. The official failure is the exact gate detecting the absent theorem, not a Lean failure in the proved infrastructure. No module exhausted a strike cap. `dev/probe/Info.lean` is an unused query scratch file and was never compiled.

## Boundaries

All created files are inside the assigned scope. No Git command, install, configuration/toolchain edit, dependency rebuild, sub-agent, session control, or write outside the scope was performed. `environment/`, the frozen targets, and the supplied `HoleCharts.lean` were preserved.
