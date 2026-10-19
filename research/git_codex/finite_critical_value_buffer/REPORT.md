# Finite critical-value buffer — actual source

Task ID: `CX-FINITE-CRITICAL-VALUE-BUFFER`.
Owner/model attribution: Codex subagent `/root/progress_deepseek`; this is not external DeepSeek work. No model version is inferred from a Git author name.
Scope: this directory only. This elementary theorem is a new proof, not a review of any other author.

## Exact theorem

```lean
Poincare4D.FiniteCriticalValueBuffer.exists_right_buffer
    {B : Set ℝ} {a b : ℝ} (hab : a < b)
    (hfin : (B ∩ Set.Icc a b).Finite) (ha : a ∉ B) :
    ∃ s : ℝ, a < s ∧ s < b ∧ Disjoint (Set.Icc a s) B
```

The forbidden set is arbitrary outside the original interval. Its right endpoint may be forbidden. The finite set may be empty; neither a minimum forbidden value nor nonemptiness is required. The conclusion avoids `B` itself on the entire closed buffer, including the original regular endpoint and the new endpoint.

## Mathematical proof and precise dependencies

The finite subset `B ∩ Icc a b` is closed (`Set.Finite.isClosed`). Its open complement is a neighborhood of the non-forbidden point `a`. An open interval `(l,u)` containing `a` lies in this complement (`mem_nhds_iff_exists_Ioo_subset`). Order density supplies `a < s < min b u`. Every `t ∈ Icc a s` then lies in `(l,u) ∩ Icc a b`; if it belonged to `B`, it would both belong to the finite forbidden subset and its complement.

Direct mathematical imports are Mathlib's real-topology lemmas and separation basics, at the existing project pin `56a005855ea17e0b0958f73ec801ae140b0a1679`. No project theorem, Morse theorem, Sard theorem, manifold construction, unknown regularity certificate, or proposed homeomorphism is assumed.

## Actual consumer and honest boundary

The original countable Morse supplier uses `B` equal to the union of the critical values of the original capped manifold's interior and both original end restrictions. Its already-regular level supplies `ha`; bounded local finiteness supplies `hfin`. This theorem supplies an entire closed regular buffer before the next selected level. It does not itself prove local finiteness of those geometric critical values, construct the original Morse function, or prove the countable handle/product/Whitney/DET/Poincaré conclusions.

## Reproducibility

`python3 compile.py FiniteCriticalValueBuffer Audit` compiles only the new source and its audit with official Lean 4.35.0. `verification.json` binds the actual successful receipts, source hashes, zero-warning logs and the all-owned audit. The audit includes private/generated declarations, rejects new axioms, unsafe, partial and implementedBy, and checks every transitive axiom against `propext`, `Classical.choice`, `Quot.sound`.

Status: author source and all-owned gate recorded in verification.json; no independent mathematical acceptance is inferred solely from compilation.
