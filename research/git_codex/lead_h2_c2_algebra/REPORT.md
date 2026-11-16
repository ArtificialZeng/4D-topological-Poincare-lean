# C2A algebra delivery report

Both frozen propositions are proved unconditionally in namespace `Poincare4D.H2.C2Algebra`:
- `columnReductionTarget_holds : columnReductionTarget` (C2AReduce)
- `kernelBasisTarget_holds : kernelBasisTarget` (C2AMain)

No typing repairs or mathematical weakening were needed. C2AStatements was officially compiled before the freeze; its original SHA256 still matches STATEMENT_FREEZE.sha256.

## Module status and evidence

| Module | Lines | Official exit codes | Current receipt |
|---|---:|---|---|
| C2AStatements | 31 | 0 | build/C2AStatements-001.json |
| C2ASanity | 30 | 0, 0 | build/C2ASanity-002.json |
| C2AOps | 85 | 0 | build/C2AOps-001.json |
| C2ARow | 115 | 0 | build/C2ARow-001.json |
| C2ALift | 61 | 0 | build/C2ALift-001.json |
| C2AIndependent | 87 | 0 | build/C2AIndependent-001.json |
| C2AReduce | 85 | 0 | build/C2AReduce-001.json |
| C2AMain | 27 | 0 | build/C2AMain-001.json |
| C2AAudit | 88 | 0 | build/C2AAudit-001.json |

All official attempts exited 0. C2ASanity attempt 002 renamed its duplicated slide lemma to permit joint import with C2AOps; the mathematical examples are unchanged. Every current receipt matches its source, preserved source snapshot, log and olean. No module exceeds 300 lines. SOURCE_INVENTORY.sha256 and C2A_DELIVERY.json record the final sources and receipt mapping.

## Proof route and semantics

C2AStatements defines the requested operations and propositions. A slide is literally `Matrix.transvection i j c`: right multiplication changes column j to column j + c * column i. Negation uses a diagonal matrix, and swapping uses the explicit permutation matrix. C2ASanity verifies this convention and the sequences [slide 0 1 (-1), slide 1 0 (-2)] on [2,3] -> [0,1] and [[2,3],[4,6]] -> [[0,1],[0,2]] by exact norm_num proofs. Sanity probe 003 passed before the statement freeze.

C2AOps supplies entrywise formulas and explicit inverses for operations and lists. C2ARow uses strong induction on the absolute value of a nonzero prescribed pivot. A nondivisible entry gives a nonzero Euclidean remainder and a smaller pivot after a slide and swap; otherwise all other entries are cleared. This uses pivot natAbs instead of the suggested sum of natAbs, without changing the target. Initially zero prescribed pivots are handled by swapping a nonzero entry into place.

C2ALift embeds operations on Fin m into Fin (m+1), fixing the last column. C2AIndependent relates suffix independence to matrix-vector injectivity with a zero prefix, and proves the reduced-kernel support characterization. C2AReduce inducts on the number of columns: concentrate a nonzero row at the last column, reduce all previous columns recursively, and use the distinguished row to force the last coefficient to vanish. The zero matrix and zero-column cases are included. C2AMain transports the kernel support description through the explicitly constructed inverse list.

## Throwing audit

Official C2AAudit-001 exits 0. It checks both theorem types against the frozen definitions and expanded literal target statements. It checks all 118 declarations owned by the eight mathematical/sanity modules, including private/generated declarations, rejects forbidden owned declaration flags, and traverses 7578 transitive constants. It throws on any axiom other than propext, Classical.choice or Quot.sound. Both target theorems have exactly these three standard axiom dependencies. The full evidence is build/C2AAudit-001.log and its source-bound receipt.

No unproved self-contained 40–70-line sublemma remains. No unresolved proof step is assumed. There are no project imports.

## Scope and limitations

This completes only the assigned integer algebra half of H2 leaf C2. Realization of these operations by geometric handle slides is the separate consumer leaf. The full Freedman formalization is not claimed complete. Independent review has not been performed; this is an author-compiled, throwing-audited delivery for Claude.

All file writes are inside the assigned directory. No Git commands, installations, network, subagents or environment edits were used. Operational exception: initial broad reference-reading tool outputs exceeded the requested 8 KB display cap and were truncated; subsequent tool outputs were bounded. Probe failures and successful probes are preserved under dev/probe/runs; they are not official evidence or official build strikes.
