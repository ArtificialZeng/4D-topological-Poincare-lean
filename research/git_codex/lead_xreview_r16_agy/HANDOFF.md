# HANDOFF — LEAD-R16-AGY-XREVIEW

Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_xreview_r16_agy`

## Deliverables Completed
1. `REVIEW_ROW4.md` — Independent audit of `codex-2/research/git_codex/lead_row4_refreeze_r16_cx` (`R4XStatements.lean`, `R4XAssembly.lean`, `R4XInhabit.lean`, `R4XAudit.lean`) vs `R4DStatements.lean`, D1/D2, and `R4A*`.
   - Verdict: **ACCEPT WITH CHANGES** (`upper_subset` `⊆` → `upper_eq` `=` at `R4XStatements.lean:69`; add spine protection to `ChildCollar` at `:38-49`).
   - Canonical recommendation: **`R4X` with the 2 mandatory changes** (porting `R4AInhabit`'s non-vacuity/refutation-resolution/block-interior-smoothness theorems). Flagged root-block thinning gap shared by `R4X`, `R4A`, and `R4D`.
2. `REVIEW_RETAINED.md` — Independent audit of `codex-4/research/git_codex/lead_retained_geometry_r4_cx` (`RGXStatements.lean`, `RGXActual.lean`, `RGXAdapters.lean`, `RGXLocalCollar.lean`, `RGXSanity.lean`, `RGXAudit.lean`) vs R3, D7, and `RGA*`.
   - Verdict: **ACCEPT**.
   - Canonical recommendation: **`RGX` as-is** (cleaner 80-line contract, automated R3↔R4 constructor diff in `RGXAudit.lean:109-148`, proved `RGXLocalCollar.lean`), porting `RGAConsumerExamples`, leaner R1 adapter (`allNodeSpines` + `pullbackChartedSpace`), `certOffChart_compat`, and `regular_subset_intrinsic` from `RGA`.
3. `REVIEW_B2R2.md` — Independent audit of `codex-3/research/git_codex/lead_h2_b2_chain_r16` (`B2CStatementsR2.lean`, `REFREEZE_NOTE.md`, `exists_admissible_not_b2s2_R2`) and soundness analysis of `dispatch/LEAD-R16-H2-B2/PROMPT3.md`.
   - Confirms `AdmissibleInput` matches what A2/A3 supply (not H1 alone), and `exists_admissible_not_b2s2_R2` validly refutes `B2S2` under arbitrary open `D.N`.
   - Proves connecting orbits of `S.V` avoid `closure D.N` across all 3 faces (including bi-invariant `Z.side`) **if `closure D.N` itself is saturated**, and exhibits **four concrete failure modes in PROMPT3 as stated** (including a direct counterexample to deriving `hOld` and `B2CMarkedTrajectoryCutoffSupply` from `connecting_orbits_avoid_collar` even on an ideal saturated product collar `Sphere4 × ([0, 1/4) ∪ (3/4, 1])`), with the 3-part minimal sound repair.
4. `MERGE.md` (20 lines, ≤ 30 lines) — Concise canonical choices and port lists.

## Lead Decisions Needed
1. Ratify the 2 mandatory edits to `R4XStatements.lean` (`⊆` → `=` and `ChildCollar` spine protection) and decide whether universal `graftPi1Target` should also add root-block thinning to `Graft` or specialize to the actual thinned-root placement.
2. Adopt `RGX` as canonical for Retained Geometry R4 and migrate downstream consumers from opaque `ActualSBDefining.actualSBDefiningData` to `ActualStableStage.definingData` (and Row 10 consumers forward to R4 rather than backward to R2).
3. Amend PROMPT3 R1–R2 before freezing `B2CStatementsR3.lean` to: (a) saturate `closure D.N` itself + add `frontier Z.carrier ⊆ D.N`, (b) add the Milnor collar-band invariant `S.f '' Crit S ⊆ (δ, 1 - δ)` separating critical heights from the horizontal collars, and (c) tie `C.strip.V` (and `B2CMarkedTrajectoryCutoff.strip.V`) to `S.V` on `D.N`.
