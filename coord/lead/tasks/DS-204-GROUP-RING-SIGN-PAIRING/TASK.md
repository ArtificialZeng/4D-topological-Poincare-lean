# DS-204-GROUP-RING-SIGN-PAIRING

Owner DeepSeek CLI, exclusive /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-204-group-ring-sign-pairing/. Existing original DS203 draft preserved; its geometric target was recovered by Codex, do NOT redo it. No other writer/model is active in this new scope. No Desktop host writing. Root now coordinates under latest direct human authority.

## One genuine bounded algebraic producer

Already proved and compiled: DS097 at 5b38e52b8, research/git_deepseek/DS-097-opposite-sign-pairing/OppositeSignPairing.lean, Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing. It pairs signs from an ordinary integer sum. Reuse/import it read-only; do NOT duplicate its proof. New task is the missing GROUP-LABEL-PRESERVING strengthening, needed when Whitney intersections are paired in a nontrivial working fundamental group.

Freeze and prove the following actual raw statement (appropriate namespace):

```lean
variable {I G : Type*} [Fintype I] [Group G]
theorem exists_label_preserving_opposite_pairing
    (label : I → G) (sign : I → ℤ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ)) :
    ∃ σ : I ≃ I, Function.Involutive σ ∧
      (∀ i, σ i ≠ i) ∧ (∀ i, label (σ i) = label i) ∧
      ∀ i, sign (σ i) = -sign i
```

Add classical/DecidableEq locally as required, not a finite-G assumption. Empty I is allowed. Do not assume per-label zero sums, equal positive/negative cardinalities, an equivalence or the desired pairing as inputs; derive per-label zero from hzero by coefficient evaluation.

Suggested reuse route: for each g:G derive zero signed sum on subtype {i // label i=g}; invoke DS097 on that fiber. Assemble the family of involutions via the actual sigma-fiber equivalence (Mathlib Equiv.sigmaFiberEquiv and sigmaCongrRight, check exact API) or a proved dependent transport. Labels may be infinite; fibers are finite because I is finite. This is the underlying additive group-ring statement, not multiplication or a trivial-group restriction.

Real consumer: Codex3's actual cleanSphereSheetArcsTarget_holds at ec7debb99 builds a Whitney circle from any two distinct actual common-sheet points. This new algebra producer supplies opposite-sign SAME-group-label pairs from a zero group-ring intersection sum. The actual geometric sign/whisker/group-ring comparison, null-homotopy of that exact Whitney circle, immersed/framed/embedded disks remain MISSING; do not claim them. Reference: ordinary coefficientwise free-abelian/group-ring signed pairing used in Freedman section10; no invented page attribution.

## Scope and validation

Use existing DS097 official4.35 environment/objects and an owned bounded wrapper; no reinstall/config/account/API change. Compile raw Target first, Main next, exact original-data consumer plus all-owned private/generated #print axioms/std3/safety gate. Only propext/Classical.choice/Quot.sound; no sorry/admit/axioms/unsafe/partial/implementedBy. Preserve failures/source snapshots and final report/receipt/manifest. Do not run global build or re-audit unrelated work. No Git/models/other-scope edits/public push; root commits after actual handoff. On concrete compiler issue try bounded repairs then report exact next obligation rather than calling the already-proved human theorem open/unreachable. Continue this exact packet through receipts, not another task or endless goal.
