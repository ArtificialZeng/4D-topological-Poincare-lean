# DS097 — exact opposite-sign pairing from algebraic zero

Owner DeepSeek, existing isolated /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4. Exclusive NEW scope research/git_deepseek/DS-097-opposite-sign-pairing/. DS096 is transferred to Codex after repeated derivative-API stalls; do not edit/retry it or any previous source. One mathematical module and Audit only are sufficient.

The Whitney construction needs actual pairings of opposite signed intersection points, not just a signed sum. This task supplies that finite combinatorial implication. It DOES NOT define geometric intersection signs, prove a geometric intersection number is zero, supply algebraic/geometric dual spheres, or create disks/moves. Those geometric inputs remain separately missing. Source search of current actual transverse/Whitney modules found no existing balanced-sign involution producer; reuse Mathlib cardinal/equivalence facts instead of reproving finite set theory.

Exact theorem (type arbitrary finite I, classical instances okay):
```lean
theorem exists_opposite_sign_pairing
  {I : Type} [Fintype I] (sign : I → ℤ)
  (hsign : ∀i, sign i=1 ∨ sign i=(-1))
  (hzero : ∑i,sign i=0) :
  ∃ σ : I ≃ I,
    Function.Involutive σ ∧
    (∀i,σ i≠i) ∧ (∀i,sign (σ i) = -sign i)
```

Constructive finite-data route: prove cardinalities of P={i|signi=1} and N={i|signi=-1} equal using hzero and Finset.sum_ite/filter. Obtain P≃N using Fintype.equivOfCardEq. Decompose I into P⊕N (equiv sumCompl or explicit inverse), swap using this equivalence. Prove involution/no fixed points/opposite signs. Do not accept equal cardinalities, a pairing/involution or a desired equivalence as a new final premise. Empty I must remain valid without adding Nonempty.

Then prove an endpoint-selection corollary: for any i, σ i distinct and sign opposite (already in main conclusion; no unnecessary wrappers). Stop after main+owned audit; no report-sized boilerplate or unrelated algebra.

Use existing official4.35 environment /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-095-actual-whitney-circle/environment.json with newobjects. Mathlib imports Algebra.BigOperators/Finset.Card/Fintype.EquivFin as needed; only narrow named APIs. Write source early and compile, no whole repo/coordination search. Core sum and finite equivalence are normal Lean formalization, not an open mathematical problem.

Compile main and all-owned std3/safety Audit. Create local.gitignore allowing build/*.json and build/*.log and excluding objects/cache. Immediately create truthful READY_FOR_COMMIT.json with all .lean, successful exact source hashes/receipts/logs and build command/cwd/exit0/finished_at/log_path/log_sha256. Host commits after author exits; do not mutate Git or copy credentials. No sorry/admit/unsafe/partial/custom axioms or hidden strengthened premises. Preserve all prior WIP. Main consumer is the signed-meeting pairing stage feeding actual DS095 two-arc circles once a real orientation/zero intersection producer is supplied; this alone does not close algebraic intersection or Whitney disks.
