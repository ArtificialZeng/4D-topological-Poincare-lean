# LEAD-CX-H1-I2, continuation 3 (lead: Claude, 2026-11-16): `NetInjectiveRouting R`

Accepted (lead gate AcceptH1I2Graph): `graphReplacementLeaf_holds`, `componentTransferLeaf_holds_unconditional`,
`networkLeaf_of_injectiveRouting`. The arc leaf is with another worker (do not touch it). Your only target now:
`netInjectiveRouting_holds (R : OriginalRealization U) : NetInjectiveRouting R` (exact frozen definition in `H1I2NetRouting.lean`),
then `networkLeaf_holds'` by `networkLeaf_of_injectiveRouting`. New module names (the old `H1I2Network` stays excluded).
Same scope and rules: probe before every official build, three official strikes per module, modules ≤ 300 lines, no Git state changes,
no environment edits. HARD OUTPUT CAP 8 KB per tool output (`grep -n … | head -40`, `sed -n` ≤ 60 lines, logs via `tail -20`).
An unresolved step is a reason to TRY, not to stop.

Route suggested by the lead (verify each step by a probe; change it if a compiled fact contradicts it):
1. Fix a side `s`. By your finite-frontier-branch theorem the frontier points of `X` on `sideSet U s` inside a band fall into finitely
   many branches; ambient `Joined` classes of side points restricted to a compact band are finitely many (local path connectedness).
2. For two side points joined in the ambient space, take the joining path; by compactness it lies under some level `b`; cut it at its
   first exit from and last entry into `X` (closed) to get sub-paths outside `X` with both ends on `frontier X`: these are
   `ArcRequest`s after shrinking supports. Choose ONE request for each pair of branches that must be merged (a spanning forest of the
   finite "ambient-joined" relation on branches, so `j` is finite and no cycle is needed).
3. Disjoint supports: requests of a spanning forest can be made pairwise disjoint by taking supports as thin open neighbourhoods of
   paths put in general position inside the band; if exact disjointness of path images cannot be had from your current lemmas, FIRST
   prove the statement with the disjointness clause isolated as one named hypothesis
   (`netInjectiveRouting_of_disjointPaths`), freeze that hypothesis, and report it; that reduction is an acceptable deliverable.
4. `b` and the depth `d`: `d` must be uniform; take it from the level bound your surjectivity proof already uses.
Final message ≤ 15 lines: official exit-0 modules, exact theorem names, what stays open with its frozen name.
