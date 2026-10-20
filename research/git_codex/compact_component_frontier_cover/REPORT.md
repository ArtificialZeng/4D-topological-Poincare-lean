# Compact component frontier cover

AUTHOR_COMPILED: one mathematical module plus all-owned Audit, both official Lean 4.35.0 first-attempt exit 0, zero warnings, current-source stable.

`Poincare4D.CompactComponentFrontierCover.exists_finset_component_cover` proves exactly: for any topological locally connected space X, open U, compact C, and C subset U, there is s : Finset X with every representative in C and C covered by the union of the ACTUAL `connectedComponentIn U x` over x in s. The proof uses openness of these actual component sets, their actual point membership, and compact finite subcover, then converts the finite set to a Finset. No finite-cover or component certificate is an input.

`exists_finset_component_representatives` retains that same cover and additionally proves every actual component meeting C equals one of those representative components. It applies `connectedComponentIn_eq` at an actual common point. No quotient-component machinery or extra separation/compactness hypothesis is introduced.

The first successful receipts are `CompactComponentFrontierCover-001` and `Audit-001`. Audit enumerates all declarations by owned module ID, including generated/private/internal declarations. All 3 owned declarations (the two theorems and one generated simp lemma) use only propext, Classical.choice, and Quot.sound; owned axioms, unsafe/partial declarations and implementedBy replacements are rejected. Current source/log/object/environment fingerprints match both receipts. No repeated or dependency compilation was performed.

The only mathematical imports are Mathlib locally connected topology and compactness. The official435 executable and existing LEAN_PATH were read from the root native environment; only this scope's objects directory was prepended. No old source, global environment, Git/index/state, registry or DS113 scope was edited. The exact host-file list and hashes are in READY_FOR_COMMIT.json.

This is the finite-representative helper for the parent's separate filled-hull argument. It does not prove component-frontier crossing, compactness of the filled hull, a full end-improvement theorem, or closed Morse-tail cleanup. DS113 owns the separate frontier/crossing lemmas. No Poincare, geometric or pi1 assumptions enter either theorem.
