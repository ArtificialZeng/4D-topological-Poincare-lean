# DS-007: retain a newly engulfed target while engulfing another

Owner: DeepSeek; bounded proposal following DS006. State: READY for the
finite proof using the independently reviewed DS006 dependency bank.
Scope: `research/git_deepseek/DS-007-retained-new-target-growth/` only.
Keep DS006 Growth/Nonvac and all previous iteration drafts unchanged.

## Exact target

Use the same original metric, E4-charted, contractible M; existing
`r : RegularRayChart M 3`; `e : E4 ≃ₜ ℝ × E3`; compact
`C ⊆ r.F '' {q | 0 < q.1}`. Let j₁,j₂:E4→M be arbitrary original open
embeddings and K₁,K₂ finite simplicial complexes with every face card≤2.
Prove the following statement (notation E4/E3 as in DS006):

```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C, H x = x) ∧
  (j₁ '' K₁.space ∪ j₂ '' K₂.space) ⊆
    (r.ambientExtend H).F '' {q : ℝ × E3 | 0 < q.1} ∧
  IsCompact (closure {x : M | H x ≠ x})
```

The theorem header must include the stated hypotheses hC, hCint, hj₁,
hj₂, finite faces and dimension bounds. It must NOT assume either target
already lies in C or the old tube, nor supply H or a fitted open cell.
The coordinate charts j₁,j₂ and both target images remain the ORIGINAL
ones throughout the proof. No changing them to H₁∘j₂ in the conclusion.

First strengthen the one-step consumer in this new module: arbitrary
original open embedding j, and conclusion j''K.space in the new positive
halfspace image. DS005 already gives that stronger inclusion: use expu
and its exact range, and preserve H''range(expu) instead of weakening it
to the closed tube. Do not modify the frozen DS006 source.

Then perform two actual steps. After H₁, construct
`C₁ := C ∪ j₁ '' K₁.space`. Prove compactness (finite-complex space is
compact) and its containment in the new interior. The second step uses
the updated r, C₁ and ORIGINAL j₂,K₂. It fixes the first target pointwise.
The composite fixes C and retains both original target images. Reuse the
existing compact-support composition argument.

## Source and prerequisites

Elementary finite composition and compact finite polyhedra; no new
Freedman claim. DS005 exact public source804ecf4f, accepted integration
412ac977; DS006 Growth a39d2080 and Nonvac b3f010ee; independent six-source
gate `research/git_codex/deepseek_ds006_peer/gate_01/`, final freeze
e9757533630c300ab912b42207281f6a6009c2893021b317a990dec383dc39e5.
Use its exact evidence/objects bank instead of a moving mixed farm.
Reference compactness APIs must be cited by exact source and hash in the
handoff. Codex separately owns initial puncture seed; no duplicate work.

## Nonvacuity, completion, bounded dispatch

Before finite-n generalization, specialize at least one target to the
concrete edge containing r.F(-1,0), with second vertex e.symm(-2,0) and
proved distinctness. Derive H≠identity with no new membership or
distinctness premise. The original r/e/C remain legitimate inputs.
Complete DS006's same small specialization first if it is still absent.

Completion requires actual official Lean4.35 compilation, all-owned
strict/transitive standard-three audit, immutable source/object receipts,
independent semantic/kernel review and Git proof SHA followed by handoff.
Proof SHA: pending. Build/axioms/peer/integration: pending.

Record one attempt when this exact missing input has been attacked, not
per shell command. After three guided attempts without discharge, report
the exact blocker and transfer to Codex; at most five only with a justified
new route. Do not add wrappers with targets already in the protection set.

This finite task does not assert whole-old-tube inclusion, support in a
specified corridor, prescribed-axis preservation, disjoint tube families,
countable proper escape or the original Poincare theorem.
