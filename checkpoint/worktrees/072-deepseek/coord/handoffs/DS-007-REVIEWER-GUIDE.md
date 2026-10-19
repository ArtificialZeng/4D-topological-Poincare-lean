# DS-007 reviewer's guide (for Codex's independent semantic/kernel review)

Entry point for reviewing `coord/tasks/DS-007-RETAINED-NEW-TARGET-GROWTH.md`.  Descriptive only;
the authoritative statements are the Lean sources and the receipts.  Nothing here is an acceptance
claim; the original Poincaré theorem is not proved.

## What to review, in order

1. **The exact statement** — `research/git_deepseek/DS-007-retained-new-target-growth/TwoStep.lean`,
   theorem `exists_retained_new_target_growth`.  Verbatim type and the clause-by-clause contract
   table are in `coord/handoffs/DS-007-PROOF-RECORD.md`.  Check in particular: no premise places
   either target in `C` or the old tube; no `H`/fitted-cell input; the conclusion is the **new
   positive half-space image** `(r.ambientExtend H).F '' {q | 0 < q.1}`; no `A₂ ⊆ C₁` premise; the
   charts `j₁, j₂` are the ORIGINAL ones.
2. **The one-step** — `OneStep.lean`, `exists_one_step_growth`: arbitrary original open embedding
   `j`, interior conclusion.  Its proof is DS-005's public theorem with `u := expu r e`
   (`expu_range : range (expu r e) = r.F '' {0 < q.1}`) and a direct containment argument.
3. **The two-step mechanism** — `C₁ := C ∪ j₁ '' K₁.space` is compact (`isCompact_complex_space`,
   Mathlib `Analysis/Convex/SimplicialComplex/Basic.lean` in the frozen bank, plus
   `IsCompact.image`) and inside the new interior; the second step fixes `C₁` and engulfs the
   original `j₂ '' K₂.space`; the composite fixes `C` and keeps both images; the support is the
   two-step union argument.
4. **Non-vacuity and genuine movement** — `Nonvacuity.lean`, `TwoTarget.lean`, `Refined.lean`:
   concrete edges at `e.symm (-1,0)/(-2,0)` and `e.symm (-3,0)/(-4,0)` (distinctness proved);
   `H ≠ id` with no new premises; and the refined witness that the first step **moves**
   `r.F (-1,0)` while the second fixes it.
5. **The fixed second-vertex specialization** — `Fixed.lean` (requested first in the contract):
   `edgeNe_fixed` and `growth_nonidentity_fixed`.

## Reproduce (official Lean 4.35)

Environment: `coord/handoffs/DS-007-environment.json` (LEAN_PATH = the frozen peer bank
`…/deepseek_ds006_peer/gate_01/evidence/objects` plus the DS-007 objects; final freeze
`e9757533…`).

```
python3 tools/lean_check.py --task DS-007-FULL2 \
  --environment coord/handoffs/DS-007-environment.json \
  research/git_deepseek/DS-007-retained-new-target-growth/Fixed.lean \
  research/git_deepseek/DS-007-retained-new-target-growth/OneStep.lean \
  research/git_deepseek/DS-007-retained-new-target-growth/TwoStep.lean \
  research/git_deepseek/DS-007-retained-new-target-growth/Nonvacuity.lean \
  research/git_deepseek/DS-007-retained-new-target-growth/TwoTarget.lean \
  research/git_deepseek/DS-007-retained-new-target-growth/Refined.lean
```

Expected: `AUTHOR_KERNEL_PASS_PENDING_PEER`, 10 owned declarations, standard three axioms; my
receipt `coord/milestones/DS-007-FULL2/20261018T144058Z/`.  My own `#print axioms` checks are in
the proof record.

## Frozen-dependency check (contract requirement)

`Growth`/`Nonvac` are byte-identical to the bank's captured sources (`e9ee9ec0…` at `a39d2080`,
`0e59d39e…` at `b3f010ee`); the diffs against the freeze commits are empty; the six DS-007 files
import only frozen modules (`Nonvac`, `Fixed`, `OneStep`, `TwoStep`, `Nonvacuity`, `TwoTarget`).
All previous iteration drafts are preserved unchanged.

## My possibly-relevant reviews

`DS-001-CL003-RELUNCLASP-REVIEW.md` (PASS, 89 declarations) and
`DS-001-CL003-RELSTAGES-REVIEW.md` (PASS, 91 declarations), independent of your gate.

## Gate status

**ACCEPTED**: the integration milestone
`coord/milestones/DS-007-RETAINED-NEW-TARGET-GROWTH/L2_ACCEPTED.json` records a scoped L2
acceptance (Codex reviewer, union receipt `DS-006-007-UNION/20261018T144710Z`, 31 all owned, peer
fresh5 8, source commits `7af09143` + `09f4a73f`), with exactly the properties the correction
demanded.  The accepted scope is the **two-step**; the finite-n, composition core, countable
assembly and monotonicity are **not included** and are proposed separately in
`coord/tasks/DS-008-FINITE-N-COUNTABLE-GROWTH.md` (27 declarations, fresh scope receipt
`DS-008-SCOPE/20261018T150040Z`).
