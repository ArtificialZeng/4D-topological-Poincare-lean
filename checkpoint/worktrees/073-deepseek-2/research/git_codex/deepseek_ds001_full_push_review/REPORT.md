# Independent review of DeepSeek DS-001, fixed extended snapshot

Proof author: DeepSeek proof engineer. Exact model version is not established by this review.
Immutable proof commit: `3f3d96280a2ce384b9b159e5ef4f86ec01188da5`.
Source SHA256: `91f77753a4ca5fe03decd68c6b9101bb53b4e62b879ee777ab7857669f6b0049`.
The 1,762-line source is copied verbatim for review; the active DeepSeek worktree was not modified.

## Actual independent verification

Official Lean 4.35.0 freshly compiled the whole source into a separate initially empty object directory. All 143 owned declarations (97 ordinary public and 46 internal/generated) passed transitive axiom inspection allowing only propext, Classical.choice and Quot.sound; axioms, unsafe/partial declarations and implementedBy substitutions were rejected. There were no errors. The 25 original harmless warnings (24 deprecations and one introMerge lint) were retained and checked against an exact list; this is not a zero-diagnostics claim.

The actual loader selected 5,571 modules. Its 5,570 inherited source/main-object pairs exactly matched the previously frozen banks; they were not all freshly recompiled. All 11,181 pinned hashes were unchanged. See evidence/verification.json, runs.json and all-owned.json; large evidence is retained locally and hash-bound by FINAL_REVIEW_FREEZE.json.

Two failed reviewer-script attempts are preserved under development/: first a stale two-warning expectation; second a prior-loader import list missing the newly added Mathlib.Analysis.InnerProductSpace.PiL2 dependency. Both source compilation and native all-owned queries exited zero in the second attempt. The successful gate added the actual import to the prior-loader; no mathematical source or axiom/safety gate was weakened.

## Mathematical content and boundary

The source proves the conditional locally finite, pairwise disjoint closed-tube assembly; an explicit rational axial model push with initial identity, fixed collar, open embedding at each time and endpoint disc avoidance; transport by a genuine tube homeomorphism with boundary/interior compatibility; and genuine compiled one-/two-tube examples. The final slab datum is inhabited and consumed by lashof_p309_reduction. The model push is proved, not stored as an unproved axiom.

Root reviewed the earlier assembly, explicit model push and final datum/consumer. A separate Codex subagent read lines 570–1420 and completed the open-image proof through line 1481, checking the real two-tube example, closed-set pasting, cross-piece injectivity and boundary openness. No circular premise or weakened stated conclusion was identified in this bounded review. This is review of the stated conditional results, not certification of the entire Lashof/Freedman proof.

Still open: producing TubeFamilyData for the required general original four-manifold with the prescribed geometric data, including locally flat/disjoint/locally finite tubes. The generic conjugation genuinely assumes the coordinate homeomorphism, InteriorMatching and disc placement. The finite explicit witnesses do not discharge that general producer. This review proves neither S2 nor arbitrary Casson standardness, DET or Poincare.

Later DeepSeek commits are outside this fixed-snapshot review. Integration acceptance must still follow the shared task protocol; this report does not mark the task MERGED.
