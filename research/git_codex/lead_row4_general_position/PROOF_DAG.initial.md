# GPL proof DAG — local author results, original theorem INCOMPLETE

Frozen names: `Poincare4D.GPL.*` in `GPLStatements`. No row-4 leaf is closed.
Sizes below count anticipated NEW Lean proof lines, not total imported work.

```text
GP-a difference-map differentiability / dimH image bound (existing)
    └─ family: dimH bad union ≤3, one arbitrarily small good vector (existing)
         └─ translationAvoidanceTarget_holds (PROVED here)
              └─ freeLoopAvoidanceTarget_holds (PROVED here)

GP-a + compact shell separation + smooth cutoff isotopy (existing supplier)
    └─ supportedAvoidanceTarget (OPEN HERE: supplier import blocked)
         └─ loopAvoidanceTarget (OPEN: based, protected-neighbourhood version)
              └─ native chart subdivision and finite-cover induction (OPEN)
                   └─ loop part of B4b / B8c / B9 / B10 (OPEN)

relative smoothing of null homotopies (OPEN)
    └─ relative immersion / finite self-crossings production (OPEN)
relative Sard for a 4-dimensional difference map (OPEN)
    └─ diskTransversalityTarget (OPEN coordinate interface)
         └─ avoid singular values + R2 chart/finite-ledger bridge (OPEN)
              └─ disk parts A9.4 / B4a / B4b / B8c / B9 / B10 (OPEN)
```

## Leaves and suitable proof budgets

| Node | Status | Size | Weaker prover suitability |
|---|---|---|---|
| union disjointness from pairwise disjointness | PROVED | 8 lines | Yes, set membership only |
| countable translation avoidance of unions, uniform dimH bound | PROVED | 9 lines | Yes, once GP-a is available |
| continuous free loop homotopy, closed ends and displacement | PROVED | 25 lines | Yes, topology and norm estimates |
| extract all-time compact support / fixed-neighbourhood control from GP-b | OPEN; missing transitive olean | 80–160 estimated | Yes after the supplier is loadable; no original geometry |
| based loop specialization | OPEN | 40–80 estimated | Yes after preceding node |
| scalar cutoff/point vs disk avoidance | Existing techniques; not implemented here | 100–250 estimated | Suitable with frozen explicit parameter data |
| explicit chart-coordinate/R2 ledger bridge | OPEN | 150–350 given geometric inputs | Experienced Lean prover; ensure same oriented chart and regular loci |
| native continuous loops → finite smooth chart pieces | OPEN | No bounded plan yet | No; needs exact stage geometry and approximation interface |
| finite chart COVER induction | OPEN | No bounded plan yet | No; preserve earlier avoidance and fixed collars quantitatively |
| relative Sard/critical values, dimension 4→4 | OPEN | No credible ≤400-line plan from supplied library | No; strict dimH avoidance is insufficient |
| relative immersed disk production from null homotopy | OPEN | No bounded plan | No; cannot be achieved by ambient isotopy of an arbitrary map |
| cap pairing / Whitney boundary normal data / framing / Norman trick | OPEN, outside this scope | Unbounded here | No; these remain consumer-specific geometry |

## Exact stopping reason

The only attempted GP-b import failed in probe 003 because the read-only
environment resolves a transitive `Perturbation` module to a missing object.
No environment repair was authorized. Restoring a compatible supplier object
is the lead's environment task; it is not a mathematical assumption.
Even after that repair the disk route still lacks a relative regular-value
theorem and relative smoothing/immersion. The coordinate disk target does not
pretend to be the full manifold or native row-4 target. Proofs here use no open
target as an assumption. No new dispatch or priority decision is made.
