# Phase1 report — LEAD-CX-ALPHA-ACTUAL

**Status: PARTIAL / review ready.** Three code-indexed alpha statement modules, the proof plan and sanity/audit checks are complete. A fully geometric T-to-associated-S selection/realization statement has NOT been frozen: the compatible actual tower/compactification objects are missing from this overlay. This limitation is explicit, not hidden in a free association predicate. No frozen target has been proved. The original theorem remains INCOMPLETE.

## Delivered, with the exact scope

- `treePathDesignOfTarget`: candidate code existence and universal path/disks construction for EVERY finite-prefix coherent Cantor code of T, with six-stage depth, no empty paths, nonempty levels, separated disk family and AdmissibleDesign. This candidate-code statement is weaker than geometric associated-S existence.
- `actualAlphaRecognitionTarget`: the full ideal endpoint specialized to the SAME branch code and chosen disk family, including extraction of a homeomorphism with the exact equation on any supplied collar parametrization contained in protectedCollar. It does not identify an actual Casson quotient by its name.
- `actualAlphaDesignQuotientTarget`: the explicit carrier A_S, its Wh quotient Phi_S (retaining height0 classes), and the alpha-half proper quotient map to the full alpha design quotient, with the exact representative/kernel equations. The actual embedding Phi_S into CH is not an input and is not produced here.

The statement modules contain explicit definitions and necessary membership proofs only. There is no new axiom or theorem asserting any frozen target. The sanity module proves candidate-code non-vacuity, a valid nonuniform-sign code with distinct same-length-word path sets, path lengths, carrier closedness and inner-seam facts. The nonuniform witness has unary valence and varies signs; it is not a geometric associated-S certificate or a kink-count-variation test.

## Missing geometric definition/association boundary

Freedman's third association condition uses actual ordered S–B tail embeddings into six-stage towers. Prefix agreement of signed paths does not express that condition. The accepted root adapter does not supply the needed heightwise geometry. The beta specification now explicitly has the same gap: its BetaPresentation is an input interface and its geometric producer is missing.

This packet therefore does NOT substitute the repeated-tree code for the actual associated S(T), does not invent an arbitrary Prop named Associated to assume success, and does not claim a canonical quotient depending only on T without choices. The alpha specialization is universal in the chosen coherent code so it will apply to the one eventually produced geometrically. A compatible shared geometric statement package must still connect those actual labels/embeddings to this code and Phi_S. SPEC and PROOF_DAG spell out the exact missing outputs and the proposed beta meeting equation.

## Official receipts

Commands: `python3 environment/build.py <Module>`, unchanged prepared Lean4.35.0 environment with 240s/8GiB caps.

| Receipt | Exit | Peak RSS KiB |
|---|---:|---:|
| [ActualAlphaDesignQuotientTarget-001.json](build/ActualAlphaDesignQuotientTarget-001.json) | 0 | 3767472 |
| [ActualAlphaRecognitionTarget-001.json](build/ActualAlphaRecognitionTarget-001.json) | 0 | 3671696 |
| [ActualAlphaSanity-001.json](build/ActualAlphaSanity-001.json) | 0 | 3668688 |
| [ActualAlphaTreeTarget-001.json](build/ActualAlphaTreeTarget-001.json) | 0 | 3794160 |
| [AuditActualAlphaDesign-001.json](build/AuditActualAlphaDesign-001.json) | 0 | 4134880 |

All five official attempts exited0. No kill, dependency rebuild or environment/config edit. The final audit enumerates all 56 constants in the three statement modules and sanity module, including generated/private names; rejects axioms/unsafe/partial/implementedBy declarations and nonstandard transitive axioms; checks all targets are Prop definitions in their frozen modules; rejects target _holds declarations; and checks imported supplier origins and the exact idealTheorem81_holds type. Output: `ACTUAL_ALPHA_PHASE1_STATEMENTS_SANITY_STD3_PASS`.

## New probe ledger

Runs001–004 belong to the lead's prepared environment testing; run004 was the supplied passing import baseline. They are retained unchanged and are not worker strike counts. Our work starts at005.

| Run | Exit |
|---|---:|
| [005-Imp](dev/probe/runs/005-Imp/log.txt) | 0 |
| [006-ActualAlphaTreeTarget](dev/probe/runs/006-ActualAlphaTreeTarget/log.txt) | 0 |
| [007-ActualAlphaRecognitionTarget](dev/probe/runs/007-ActualAlphaRecognitionTarget/log.txt) | 0 |
| [008-ActualAlphaDesignQuotientTarget](dev/probe/runs/008-ActualAlphaDesignQuotientTarget/log.txt) | 0 |
| [009-ActualAlphaSanity](dev/probe/runs/009-ActualAlphaSanity/log.txt) | 1 |
| [010-ActualAlphaSanity](dev/probe/runs/010-ActualAlphaSanity/log.txt) | 0 |

Only worker compile failure: probe009 ActualAlphaSanity, exit1. Lean needed explicit Fin1 witnesses after unfolding the chosen trees; an exploratory norm_num did not reduce the code-dependent path expression. Explicit `(0 : Fin 1)` witnesses and changing the tested sign equality to `some false = some true` fixed it. Probe010 passed. No failed official builds, no strike threshold reached. All failed draft snapshots/logs are retained; no explicit placeholder was introduced.

## Source and consumer checks

Freedman local primary text, the frozen ideal target, accepted ideal proof, generic path/disk/separation suppliers, adapter/root statements, threading review section(d), and terminal statements were read. No terminal-overlay import was attempted. The beta SPEC was absent when item1 finished, then appeared before final freeze; it and ActualBetaCommonQuotientTarget were read. The latter asks for the actual embedding g as an OUTPUT and a quotient homeomorphism r with r(B.q(g z))=designToY(z), for every design point, plus marked collar equality. Our alpha f and Phi_S are the proposed matching parameters, conditional on proving the missing geometric provenance and coordinate compatibility. No cross-overlay import, source edit or claim of an agreed/proved actual comparison was made.

All writes are confined to this scope. No Git command, network request, install, subagent, session control or environment change occurred. Target source hashes and all artifact hashes are in the freeze/manifest and handoff. Stop for independent review; do not begin proofs of the frozen statements.
