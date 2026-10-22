# CLI4 handoff — ONE global source K and actual H'

All assigned global-source normalization stages are compiled:
CP1 ALL112 → CP2 ALL133 → CP3 ALL136 (12 proof modules, std3/safety).
Import `RawGlobalSourceConsumers`; namespace
`Poincare4D.ActualGlobalSourceNormalization`.

`rawGlobalSourceNormalizationConsumer X d S P G` returns positive epsilon,
N indexed by the ORIGINAL BranchLabel P, and a concrete GlobalNormalization Z.
Its fields give ONE K, both joint smoothness directions, K0=id, exact forward
AND inverse restrictions on EVERY original translated G.delta/G.rho room,
one common compact support inside originalDomain G and interior S×C, whole
zero-axis and frontier-cylinder pointwise fixation, and original-domain
preservation in both directions. The same N witnesses are selected once from
the existing supported producer and used in the global assembly.

`movedMap G Z.K t p = G.H (Z.K t p)` by definition.
`Z.moved_smooth`, `Z.moved_rank`, `Z.moved_axis`, `Z.moved_frontier`,
`Z.branch_eq`, and `Z.endpoint` retain all native original-map conclusions.
`finalMap Z` is the actual H'=G.H∘K1; `finalMap_eq`, `finalMap_smooth`,
`finalMap_rank`, `finalMap_axis`, and `finalMap_frontier` are direct downstream
APIs. Derivatives retain the native product chart structure.

`rawOrientedGlobalSourceConsumer`, under explicit genuine ambient oX and
ContractibleSpace S, returns that SAME Z and rewrites both original endpoint
formulas with the SAME left-normal-determinant Bool, plus literal signedSwap.
No independently selected normalization replaces the assembled witnesses.

`assemble` exposes the finite List.foldr construction. `assemble_Q` identifies
its support with the actual finite union. `assemble_empty` proves real identity
at every time for an empty label family; the raw producer still gives epsilon>0.
Disjointness comes from the original packet's actual rooms and delta_room,
including both labels of the same representative.

Evidence: CP*.json, VERIFICATION.json, RECEIPTS.json, MANIFEST.json, and every raw
build log/source snapshot/receipt. There were 23 attempts, 20 successful and
3 failed. The initial generated unsafe recursion helper was caught, preserved,
and removed by replacing the recursive definition with List.foldr; all dependent
proofs were rebuilt before the passing gates. No safety exception or exclusion
was added. The predecessor's 206 sealed entries are unchanged. No Git, models,
foreign writes, whole-bank rebuild/hash, or host commit was performed here.

NEXT RESERVED LEAF: reconstruct genuine new FreeImmersion/CompatiblePlumbingData
G' with H equal to finalMap Z, actual smooth total-bundle normal columns and
new native jets. Do not retain stale old free-map/jet fields. Fresh radii and
canonical endpoint germs then feed SAME-G' collision/cut/actual-image consumers.
No S×closedBall preservation or equality with the old fixed thickened set is
proved. Source disk relocation, radius/outer-mark/rounding comparison, full
standard finite pair, orientation producer, framing0, embedded DET, cancellation,
product and original theorem remain OPEN. See REPORT.md for the precise DAG.
