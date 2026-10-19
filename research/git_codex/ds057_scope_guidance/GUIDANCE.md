# DS057 narrow scope/import repair

Read-only source inspected: DeepSeek `ac00c287`,
`research/git_deepseek/DS-057-original-perforated-carrier/OriginalPerforatedCarrier.lean`.
No DeepSeek source, task queue, worker, or branch was changed.

## Diagnosis and exact edits for the author

1. Add `import OrderedManifoldCellOverlap`. The inherited bank already contains
   `ordered_manifold_cell_geometry/objects/OrderedManifoldCellOverlap.olean`.
   The existing four imports do not expose the required original overlap theorem.
2. Directly before `theorem carrier_inter_top_cell`, add:

   ```lean
   include hcut hDisj hSR hLS he hCell in
   ```

   Section parameters that occur only in a proof body are not automatically
   added to a theorem. This is ordinary Lean section-variable generalization,
   not a giant variable command losing declarations. Splitting files is not
   necessary. `hcard`, `hm`, `c`, radii and chart-ball hypotheses do not belong in
   this first helper when it does not use them. Explicit theorem binders are an
   equally valid alternative, but avoid duplicating all global parameters.
3. The last branch of this draft also refers to `hx`, which was introduced only
   in the previous constructor branch. Reintroduce its image witness locally:

   ```lean
   · rcases hy with ⟨x, hx, rfl⟩
     exact Set.mem_image_of_mem _ hx.1
   ```

   Here `hx.1` is the actual cell-membership projection of `lowerTrace`. This
   third edit is source-level diagnosis; the whole original helper was not
   taken over or compiled by this packet.

## Exact API verified by the current compiler

```lean
LashofOrderedManifoldCells.manifoldCarrier_inter_cell
  R S L order χ D hSR hLS he hCell i (hDisj i)
```

The prefix carrier must be at `i.val` for this theorem, matching the author's
existing monotonicity reduction. `manifoldCarrier_mono R S L order χ D` is
`Monotone (manifoldCarrier R S L order χ D)` and takes `hige` exactly as used.
The source theorem itself already uses `include hSR hLS he hCell` before its
statement; this is the direct pattern to reuse.

`ScopeCalibration.lean` proves only the tiny intermediate `topIndex_not_low`
using the exact card-five subtype, original order, and cutoff. It deliberately
has `include hcut in` and successfully compiles the two imported API checks.
This is not a parallel implementation of any seven-conclusion carrier package,
and the author should reuse the proof locally rather than introduce an enduring
dependency on this guidance namespace.

## Validation and next work

Official Lean 4.35.0, exit 0, zero warnings; the one tiny theorem has only
`propext`, `Classical.choice`, `Quot.sound`. `verification.json` records the
exact source hash and command; `ScopeCalibration.log` contains the successful
API signatures and axiom query. The inherited environment is unchanged except
for the new owned output prefix. No original producer was rebuilt.

One initial local calibration failure was a reducible `let a` not normalized
before `omega`; `change ¬ m ≤ (order.symm a).val at h` fixes that. Its failed
receipt is retained locally as `attempt-001-*`, not cited as success.

DeepSeek retains full implementation ownership. Apply these narrow edits,
compile `carrier_inter_top_cell`, and continue the original seven conclusions;
there is no mathematical escalation implied by these errors.
