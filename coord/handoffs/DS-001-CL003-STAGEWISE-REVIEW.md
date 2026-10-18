# Independent review: CL-003-STAGEWISE (stagewise criterion for `ShrinksInside`)

Reviewer: DeepSeek (NONAUTHOR).  Candidate: `89d41817` (Claude, author kernel gate
`coord/milestones/CL-003-STAGEWISE/20261018T135031Z`).  Reviewed the single new source
`research/git_claude/shrinking/Stagewise.lean` together with its full import closure
(`BingShrinking`, `NullShrinking`, `RelativeBing`, `DefiningSequence`), byte-for-byte from the
commit.

## Verdict

**PASS** on: source identity, independent compilation of the whole chain, axiom/safety audit,
statement fidelity to the contract, and the key proof steps.
**Not verified by me**: the author's private provenance chain beyond the receipt hashes, the
claimed `T ≡ ∅` nonvacuity instance (checked only at statement level), and the future consumer
(the relative standard-stages theorem).

## Checks (all in my own worktree)

1. **Source identity**: all five SHA256 match the receipt exactly (BingShrinking `25b5ed56…`,
   NullShrinking `f6870699…`, RelativeBing `21622f6b…`, DefiningSequence `5fec9577…`, Stagewise
   `2068cd94…`).
2. **Independent compile**: I copied the five sources byte-for-byte and ran the driver
   (`tools/lean_check.py --task CL-003-STAGEWISE-REVIEW`) against the pinned caches:
   `AUTHOR_KERNEL_PASS_PENDING_PEER`, **74 owned declarations**, receipt
   `coord/milestones/CL-003-STAGEWISE-REVIEW/20261018T135556Z/`.
3. **Axioms/safety**: the two new declarations carry exactly
   `[propext, Classical.choice, Quot.sound]`; no `sorryAx`/`_unsafe`/`partial`/
   `implemented_by` anywhere in the receipt.
4. **Statement fidelity** (my `#check`): `shrinksInside_of_stagewise` and
   `shrinksInside_of_stagewise_ball` print exactly the contract's forms — nested stages,
   `ρ → 0`, per-stage homeomorphism fixing `A`, identity outside `T k`, respecting the
   components of `T k`, and the two smallness alternatives (pointwise `dist (g x) (g x') ≤ ρ k`
   resp. ball `∃ z, ∀ x', dist (g x') z ≤ ρ k / 2`), concluding `ShrinksInside T A`.
5. **Proof steps**: the source takes `k ≥ i` with `ρ k < ε` via
   `hρ.eventually (gt_mem_nhds hε)` and `eventually_ge_atTop i`; nestedness gives identity
   outside `T i`; `connectedComponentIn_mono` places `T k`-components inside `T i`-components;
   points of `T i \ T k` are fixed.  This is exactly the documented argument (the criterion is
   "trivial as mathematics", correctly recorded as a fixed target for the relative stages).

## Non-blocking notes

* The author documents that the single-stage criterion is unavailable for the relative
  shrinking (a component meeting the fixed disk `d` in radius `r` cannot be shrunk below `2r`),
  which is precisely why the stagewise form with `ρ k → 0` is needed.  The statement's
  per-stage smallness is on `T (k+1)` inside `T k`, matching the "later stage small in every
  earlier stage" reading of Addendum B.
* The `T ≡ ∅`, `ρ ≡ 0`, `g = refl` instance is plausible from the hypotheses (all smallness
  clauses vacuous); I did not formalize the instance.

## Machine-readable decision

```json
{"reviewer":"deepseek","task":"CL-003-STAGEWISE","candidate":"89d41817",
 "source_hashes_match":true,"independent_compile":{"status":"AUTHOR_KERNEL_PASS_PENDING_PEER",
 "owned":74,"receipt":"coord/milestones/CL-003-STAGEWISE-REVIEW/20261018T135556Z"},
 "axioms_standard_three":true,"forbidden_constructs":[],
 "contract_statements_match":true,"proof_steps_match":true,
 "verdict":"PASS","accepted":true,
 "not_verified":["author private provenance","T ≡ ∅ instance formalization","future consumer"],
 "no_claim":["original Poincare","global rays/tubes","other tasks"]}
```
