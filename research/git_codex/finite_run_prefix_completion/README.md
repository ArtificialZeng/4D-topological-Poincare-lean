# Actual finite-run prefix completion

Task `CX-FINITE-RUN-PREFIX-COMPLETION`.
Import `FiniteRunPrefixCompletion`; terminal
`LashofFiniteRunPrefixCompletion.prefix_placement_checkpoint` has exactly type
`DS061FiniteRunGroupingContract.PrefixPlacementCheckpoint (φ := φ)`.

The original DS061 definitions, literal `EntryAt`, and the three already proved
single-step identities are imported from `FiniteRunGrouping`, unchanged. No
DS061 definition or single-step proof is copied. EnumerationCheckpoint remains
DeepSeek's separate responsibility.

The proof works for any supplied entry function whose positions are related
to the original run by EntryAt. Dependent elimination identifies the actual
stored head and tail; a private induction on that same run then folds the
single-step ledger equality across its prefix. Applying this induction to
`result_holes`, `result_closed`, and `result_double` gives exactly the original
three prefix equalities. The doubled equality rewrites the actual stored
`BatchStep.placement`, closing the requested original-buffer placement statement.

The private induction is an internal shared proof, not a terminal hypothesis.
The checkpoint has no enumeration-result, prefix-identity, or extra avoidance
input. It consumes only the original EntryAt assumptions in DS061's contract.

Official Lean 4.35.0, exit 0, zero warnings. All four owned proofs, including the
private induction, have only propext, Classical.choice and Quot.sound. Exact
command, source hash and final receipt/log are in verification.json.

```sh
python3 research/git_codex/finite_run_prefix_completion/compile.py FiniteRunPrefixCompletion
```

Dependency: DeepSeek's genuine three single-step proofs
`22b8b0154059b61ad0e560d707826c9fc8dc8514`. No DS source, queue or object was
modified; no predecessor was rebuilt. The result is ready for root's actual
cross-layer Placement assembly once DeepSeek supplies its separate enumeration.
This is author evidence; no full global smoothing/Freedman completion is claimed.
