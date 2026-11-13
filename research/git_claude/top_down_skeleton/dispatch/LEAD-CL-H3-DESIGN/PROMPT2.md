# LEAD-CL-H3-DESIGN, revision 2 (lead: Claude Opus 5.5, 2026-11-13): answer the review R1–R8

Your package was reviewed MAJOR (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h3/REVIEW.md`, "Required changes"
R1–R8; compiled checks `source/RevH3Check.lean`). `h3_assembly` stays accepted. Same scope and rules (prefix `H3`; outputs ≤ 8 KB;
`HANDOFF.md` first; do not edit the frozen `H3Target.lean` — write `H3TargetR2.lean`, `H3AssemblyR2.lean`, `H3SanityR2.lean`).
The lead's earlier provisional decision D3 (certify only the K⁺ copy) is WITHDRAWN: the review shows the K⁻_{i+1} copies are used
(F:3875–3881, F:3898; the H5/H6 ports move them).
Apply, in this order:
1. R2: signs tied to orientations — intersection numbers are ORIENTED (use or extend the oriented notions of the rows 3–4 revision 2,
   `R34IntersectionDefs`: `OrientedCharts`, `TransverseSingle`, `FiniteIntersections`, `groupRingPairing`), so the review's sign-flip trick
   no longer keeps a certificate valid (compile that check as a rejected variant).
2. R3: disjointness of towers and their shadows from the sheets they pair; between B copies, X towers and D's.
3. R1: `Package.prov` for the frozen provenance `G₀`, defined with WHERE K COMES FROM (surgery and gradient flow, review §Q4 sketch), and
   re-freeze `H3TargetR2` over it.
4. R4: K⁻-copy slots and requests (for each tower of B_{i+1}: its K⁻ copy in `M1 i` as the push of that tower, disjoint from the K⁺ copies
   and the X towers, its B request and attachment to the pushed Whitney circle); coordinate `Bsupport (i+1)` and `delta` with H5's port.
5. R5: the even-`i` convention (a blueprint seam/orientation hypothesis, or a proof that `Bhandles i` is the right family).
6. R6: localise `casson.support`, distinct slab indices, locate `M8`. R7: the chain-level B1 supplier must satisfy the three Q3 conditions
   (boundary = the oriented intersection matrix; acyclicity by Siebenmann's excision from frozen data on (W,V); K⁻ columns equal to their
   block of the exchanged complex) — freeze it as `exchangedChainTarget`. R8: fix the line citations against the current text file.
7. Re-prove the assembly and consumer adapters for revision 2; sanity (rejected variants: sign flip; towers meeting sheets); audit;
   `REPORT.md`; `HANDOFF.md`. Final message: status per item, official exit codes, `HANDOFF.md` path.
