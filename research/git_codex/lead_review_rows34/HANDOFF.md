# LEAD-CX-REVIEW-ROWS34

**ARGUED — review complete, overall MAJOR.** Independent reviewer Codex, under Claude's lead, 2026-11-13. Full verdict table, ten-target source comparison and required changes are in `REVIEW.md`.

## Disposition

- **COMPILED — Q1 PASS.** `Poincare4D.Thm51Rows34.torusOffTarget_holds : torusOffTarget`, `source/TorusOff.lean:37`, official receipt `build/TorusOff-001.json`, exit 0. The theorem uses the exact frozen target and has no nonterminal hypothesis.
- **ARGUED — Q2 MAJOR.** `NoLinking` loses the coherent based-subgroup information. The clean-collar target omits transverse incidence and annulus-union negligibility and imposes embeddedness where the final source annuli are immersed. The row-3 data still need the geometric/algebraic-dual bridge. The other reembedding statements require the documented model-coverage and stronger marked-output qualifications.
- **ARGUED — Q3 MAJOR.** The block pin is sound but absent from the frozen `GeometricTower`. **COMPILED**, `ReviewChecks-001` proves that a block pin identifies all spine fields and, conditional on `row3OutputTarget`, supplies `Row3Output (restrictSpines hm G.spines)` for every `hm : 2 ≤ m`.
- **ARGUED — Q4 PASS_WITH_SCOPE.** The instances are honest within their labels. The zero-tree output and collar families are degenerate and fail the targets' geometric input conditions. **COMPILED**, `ReviewChecks-001` also gives a vacuous zero-tree `NoLinking` instance.

## Exact upstream change for composition

**ARGUED.** Add or require this equation for each old and new `GeometricTower`.

```lean
spines_block_eq : ∀ d v,
  spines.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)
```

**COMPILED.** `source/ReviewChecks.lean:11` shows that the existing `edge_eq` then identifies the whole `Spines` record with `carriedSpines`. The conditional consumer is at line 32. `complementStageMap` supplies the subsequent stage transport.

**ARGUED.** The explicit official `SpinesR3Assembly.finiteSpines` source has the same defining data as `carriedSpines`, with only equality-proof arguments differing. **COMPILED**, `ReviewChecks.lean:26` checks their generic defining-body equality by `rfl`. The official named module is outside the supplied `LEAN_PATH`, so its imported constant was assessed through source comparison. `spinesR3Target_holds` is a `Nonempty` theorem and supplies no identification of arbitrary chosen spine fields.

## Evidence and recovery

**COMPILED.** Final official receipts all have exit 0 and warning-free logs.

| Module | Receipt | Source SHA-256 |
|---|---|---|
| `TorusOff` | `build/TorusOff-001.json` | `c8cbda1025a0efebc8aabfc7026562d106bf3448e0ec34624a13fcceed75c237` |
| `ReviewChecks` | `build/ReviewChecks-001.json` | `85b238053a54fee028f546eed7ced097324136ed930c83ac921ab2a12b45cdde` |
| `AuditReview` | `build/AuditReview-003.json` | `efb18175011a6ce432d676de4ac3d155702c4e5aacbda47687571c397db3a398` |

**COMPILED.** The independent audit covers 406 declarations of the five reviewed mathematical modules plus `TorusOff` and `ReviewChecks`, and a closure of 82,893 constants. Only `propext`, `Classical.choice`, `Quot.sound` occur as axioms. Owned declarations pass the prohibited-feature checks.

**ARGUED.** Archived failures are scratch run 002 for `TorusOff`, scratch run 004 for `ReviewChecks`, and official `AuditReview-001`. The initial audit applied the compiler-override restriction too broadly to library dependencies and rejected `Nat.repr`. Its corrected gate checks owned compiler overrides and transitive axioms/safety. `AuditReview-002` passed with an unused-binding warning. Removing that binding produced the final clean `-003` receipt. Failed-official counts are 0/3, 0/3 and 1/3 respectively. Each check module has at most one failed scratch probe. All execution used the supplied runners and caps.

**ARGUED.** Frozen hashes and final author source/object receipt hashes match. Writes are confined to this review scope. The reviewed package retains its accepted meridian-transfer scope. Full `Row3Output` satisfiability on a low-nonterminal tree, the remaining nine target proofs, geometric input coverage and the original theorem remain open. The source-faithfulness findings are ARGUED. Acceptance of the full rows 3–4 specification requires the changes listed in `REVIEW.md`.
