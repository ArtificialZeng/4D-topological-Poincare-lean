# DS028 — concatenate actual formal spatial-germ homotopies

Owner existing DeepSeek at `/Users/zeng/Lean4D-worktrees/deepseek`, agent/deepseek. Start after the narrow DS027 final-consumer correction author-compiles; no review wait. Root selects priorities; this one distinct consumer replaces unrelated review/estate chores. No duplicate worker.

## Exact mathematical target

Use original `LashofFormalSpatialGerms.FormalGerm`, with standard topological additive-group model E and charted M/Q. P is any topological parameter space, X : Set M. Define `atTime t : C(P,P × unitInterval)` by p↦(p,t). Prove:

```lean
theorem exists_formal_path_concat
    (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (atTime 1) = reparam H1 (atTime 0)) :
    ∃ H : FormalGerm (E := E) (P × unitInterval) M Q X,
      reparam H (atTime 0) = reparam H0 (atTime 0) ∧
      reparam H (atTime 1) = reparam H1 (atTime 1) := by
  -- construct the joined actual family, not an assumed path/transitivity law
```

Include precomposition by time reversal and its endpoint laws, so two paths meeting at t=1 can be joined to connect their t=0 ends. No compactness of P or closedness of X unless a real necessity is found and justified. Do not assume pointwise parameter choices agree uniformly; the endpoint equality gives a single spatial neighborhood and a real open source of its whole section.

This is needed NOW by Codex's two-contraction point-comparison proof (Lashof printed pp298–300): arbitrary formal datum contracts to its normalized zero-fibre form, and the differential of a produced regular datum contracts to the SAME form. The path join closes those two halves. No new carrier, simplicial-equivalence certificate, regular realization or desired concatenation input.

## Actual available API / fixed commits

Integration `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe` (proof `2d7ba6eb`) contains genuine finite closed-cover BMR pasting. Read only:
1. `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_spatial_germs/FormalSpatialGerms.lean` (UniformlyAgree and quotient representatives), FormalReparam.lean (reparam laws);
2. `formal_closed_pasting/ClosedRepresentativePasting.lean` (glue_finite_closed_representatives);
3. `formal_horn_assembly/ClosedParameterRepresentatives.lean` and `FormalHornGermRepresentatives.lean` (real closed-parameter restriction adapters and gluing pattern). Do not reread their reviewed proofs unless needed for a named API issue.

Suggested implementation: actual left/right closed halves of P×I, reparam by 2t and 2t−1, shrink both spatial domains to the endpoint equality's common open W, and apply the two-piece finite closed pasting with the original overlap source. Whole-section source and literal endpoint values must survive. You may use a better proof with the same carrier/contract.

Write only `research/git_deepseek/DS-028-formal-path-concat/` (Lean, small logs/receipt, ACK and handoff). Read inherited actual environment from codex/formal_closed_pasting/environment.json; put all new objects in your own task directory, never old banks. Use official435, new-source compile, terminal standard-three audit. Avoid generic module names Contract/Spec which collide with existing modules. No all-owned native-cache census or temporary shadow aliases.

Commit working source and concise evidence. A second handoff records the proof SHA, exact endpoint assumptions and remaining obligations. No claim of d homotopy equivalence or S2 from path concatenation alone. If this exact generic statement already exists in the named inputs, report/reuse its commit and do not duplicate it.
