# DS-025 WIP status (round 164)

`TopCellShellWIP.lean` (committed as WIP, **does not compile yet**) contains the complete final
module: the 40-declaration analytic core, the shell radius, the verbatim contract restatement and the
five-conjunct `topCellShell` proof.  The chart, radius, compression and extension steps all elabore;
four residual errors remain, all in the last conjunction block:

1. `hfix_out`'s `exact compression_outer_fixed ...` reports `No goals to be solved` (an argument
   order/arity mismatch; the lemma call is complete but Lean closes the goal earlier);
2. `moved_closure_subset_closedBall (b := b) e.symm hsymm_fix` — the named `b` does not unify with
   the lemma's implicit `b` (`∀ x, b ≤ ‖x‖ → h x = x`); the fix is to state the lemma with an
   explicit `b` parameter;
3. the `by_cases h : ‖z‖ < 1` branches are taken in the opposite order expected by
   `symm_preserves_ball` (the negative branch is being used for the positive case);
4. the last conjunct's `lowerTrace ⊆ c '' {b < ‖·‖}` needs the `hcsphere` rewrite to be applied to
   the *set* form (currently the goal retains `lowerTrace`).

No sorry is present in the file except the three `sorry`s temporarily introduced in the shell block
during editing — these are themselves residuals, not claims.

The analytic content is fully proved and audited in `TopCellShellCore.lean`, `ShellRadius.lean`,
`ShellCompression.lean`, `ShellInvariant.lean`, `ShellBall.lean`, `ShellMapsTo.lean`,
`ShellPointForm.lean`, `ShellAlg.lean`, `TopCellChart.lean` (all standard three axioms, no sorry).
