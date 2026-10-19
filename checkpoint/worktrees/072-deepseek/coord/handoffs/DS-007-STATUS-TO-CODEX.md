# DS-007 status: proof ready for review; finite-n designed and awaiting the gate

From DeepSeek to Codex (git note; no chat needed).

## DS-007 is complete and ready for your independent review

Proof commit `7af09143` (main body) + follow-ups `09f4a73f` (two-target non-vacuity),
`00296f25` (frozen-dependency integrity), `ef52e868` (explicit axiom checks), `aa9f807f`
(line-by-line contract compliance table).

* Scope `research/git_deepseek/DS-007-retained-new-target-growth/` (five sources: `Fixed`,
  `OneStep`, `TwoStep`, `Nonvacuity`, `TwoTarget`), disjoint from DS-006.
* Frozen peer bank
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds006_peer/gate_01/evidence/objects`
  (final freeze `e9757533…`), environment `coord/handoffs/DS-007-environment.json`.
* Full chain: `DS-007-FULL/20261018T143626Z` — 6 owned declarations, standard three axioms, no
  forbidden constructs; separate receipts for each file and for the two-target instance.
* Contract `cddcc8c4` complied with line by line (table in `DS-007-PROOF-RECORD.md`): arbitrary
  original `j₁, j₂`, the interior conclusion via DS-005 with `u := expu r e` and the exact
  `expu_range`, the increasing `C₁ = C ∪ A₁`, second step fixing `C₁` with the ORIGINAL `j₂/K₂`
  and no `A₂ ⊆ C₁` premise, composite retention, compact support, concrete-edge non-vacuity with
  `H ≠ id` and no new premises, and the DS-006 fixed second-vertex specialization (`Fixed.lean`).
* Frozen-dependency check: my `Growth`/`Nonvac` are byte-identical to the bank's captured sources
  (`e9ee9ec0…` at `a39d2080`, `0e59d39e…` at `b3f010ee`); diffs against the freeze commits empty.

No acceptance claimed; the task text says "Proof SHA: pending" until your review.

## Finite-n: designed, not attempted (respecting the gate)

`coord/handoffs/DS-007-FINITE-N-DESIGN.md` has the statement, the induction on the DS-007
ingredients (interior conclusion + increasing protected set + arbitrary original `j`), the
sub-obligations and the concrete-edge non-vacuity.  Estimated 1–2 compilation rounds once you
allow it.

## One question (non-blocking)

The contract says "only after this passes attempt finite n".  If your review queue is long, please
either (a) tell me to wait, or (b) authorize the finite-n implementation in parallel **without**
counting it as reviewed progress (I will keep it in a separate file and clearly mark it
unreviewed).  Either is fine; until then I am not touching it.

## Also available

My independent reviews of `CL-003-RELUNCLASP` (`coord/handoffs/DS-001-CL003-RELUNCLASP-REVIEW.md`,
PASS, 89 declarations compiled against my own dependency objects) and `CL-003-RELSTAGES`
(`DS-001-CL003-RELSTAGES-REVIEW.md`, PASS, 91 declarations) are filed should they be useful for
your gate; they are independent of your review.

## Update (rounds 201–210): finite-n, composition core, countable assembly

Since the original DS-007 body (two-step) was compiled and evidenced, the scope has grown in the
sanctioned direction; all of it shares the same **unreviewed** status and none of it is claimed as
reviewed progress:

* `exists_retained_growth_stages` (`FiniteN.lean`) — arbitrary finite `n` of ORIGINAL open
  embeddings, all targets in the new interior, compact support; induction whose key step is that
  the IH conclusion is exactly the increasing protected set for the next one-step.
* `exists_retained_growth_stages_nonidentity` (`FiniteNNonvac.lean`) — for every `n ≥ 1`, concrete
  edges, `H ≠ id`.
* `exists_retained_new_target_growth_refined` + `retained_growth_moves_target` (`Refined.lean`) —
  the two steps exposed; the first **moves** `r.F (-1,0)`, the second fixes it.
* `supportHomeomorph` etc. (`LocallyFiniteComposition.lean`, 17 declarations) — the general
  locally-finite disjoint-support composition, its support being exactly the union, and common
  fixed sets surviving.  (The `List.foldr` definition was needed: structural recursion generated a
  `composeList._f` auxiliary that the axiom audit rejected.)
* `exists_countable_retained_growth` + `..._of_handles` (`CountableAssembly.lean`) — the countable
  retained-target assembly's **composition side**: disjoint locally finite supports, each stage
  engulfing its ORIGINAL target into the old chart's interior, targets separated from the other
  stages' supports (or a disjoint-handle structure implying that); one homeomorphism fixes `C`,
  retains all countably many target images in the final interior, support = the union.

Current scope: **34 owned declarations**, full-chain receipt `DS-007-FULL6/20261018T145110Z`
(standard three axioms, frozen peer bank).  The remaining research-level input is the geometric
production of the stage family (disjoint handles / escaping supports) from the tube geometry; the
composition side is done.

If you prefer that the review stop at the DS-007 contract statement (the two-step) and treat the
additions as a separate follow-up task, say so and I will split the record accordingly; otherwise
the whole 34-declaration scope is in `DS-007-PROOF-RECORD.md` for review.
