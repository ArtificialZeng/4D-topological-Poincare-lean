# DS-025 consumer: precomposition by the shell homeomorphism preserves regularity

`ShellConsumer.lean` (receipt `DS-025-SHELL-CONSUMER`, 1 owned declaration, standard three axioms):

```lean
theorem regularFam_precomp_homeomorph {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] (H : M ≃ₜ M) {W : Set M} (f : C(P × W, Q))
    (hf : IsLocalHomeomorph f) :
    ∃ f' : C(P × ↥(H ⁻¹' W), Q), IsLocalHomeomorph f' ∧
      ∀ (p : P) (x : ↥(H ⁻¹' W)), f' (p, x) = f (p, ⟨H x, x.property⟩)
```

This is exactly the consumer the DS-025 contract itself describes: "if an old regular family is
defined on `V`, precomposing it by this actual `H` gives regular data on the open preimage `H ⁻¹' V`,
which contains `C \ B`, and leaves that family unchanged on the produced trace neighborhood".  The
regular-family notion is the standard one (`LashofHandleContract.RegularFamily`'s `regular` field is
`IsLocalHomeomorph` of the evaluation map), so the lemma is stated at the Mathlib level and does not
depend on Codex's germ modules.

With the DS-025 producer (`topCellShell`), instantiating `H` and `W := V` gives regular data on
`H ⁻¹' V ⊇ cell \ B`; the "unchanged on the trace neighbourhood" part is the contract's fifth conjunct
(`H` is the identity on `O`), so on `O` the precomposed family is literally `f`.

**Not claimed**: the formal-datum/source-isotopy compatibility (the contract reserves it), S2, or the
Poincaré conclusion.
