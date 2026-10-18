# Narrow independent review of the joint bank's nine reference companions

An exact, reference-only disposition record is supportable for the nine names in `DISPOSITION_RECOMMENDATION.json`, conditional on the root's explicit decision. **The original whole-source strict result remains FAIL with exactly nine partial declarations.** This review does not enact an exception, change the policy, or declare the whole library strict-safe.

The nine declarations are compiler-generated executable companions of six unchanged Mathlib modules. They are not newly authored geometric declarations. The earlier ten-name disposition at root-supplied commit `06bb278bd2cff40305d0102037e7661876865b5c` supplies a useful record format and scope discipline, but its uniform structural-recursion explanation must not be copied here. One new case is explicitly a source-level `partial def`, and another is a coinductive logical fixed point.

## Independently executed evidence

I did **not** recompile the 35 sources. A new read-only native reader used the existing joint `fresh_gate_02/objects` as its sole `LEAN_PATH`, official Lean 4.35.0, and no output-object argument. It independently enumerated all 3,823 native declarations owned by the 35 fresh modules, including generated/private declarations. The flags reproduce the original diagnostic exactly: nine `isPartial = true`, all nine `isUnsafe = false`, `isAxiom = false`, and without an `implemented_by` attribute. The remaining declarations pass that direct strict flag test. Every declaration's collected axioms are within `propext`, `Classical.choice`, and `Quot.sound`.

The reader then starts a separate kernel-expression traversal from **all** declarations owned by the three new consumer modules:

| Module | Owned roots |
| --- | ---: |
| `AmbientRadial` | 97 |
| `GenericPuncturedRayFamily` | 31 |
| `PunctureClosedMargin` | 28 |
| Total | 156 |

This is not a check of only the three terminal theorems. Every root is listed in `reader_02/all-156-focus-roots.json`. The traversal uses the checked kernel environment, inspects each constant's type and `value? true` (including opaque values), and follows inductive constructors. It fails on a missing constant rather than silently skipping one. The union has **30,284 constants, no missing constants, no occurrence of any of the nine companions, and no occurrence of any of the nine corresponding logical main names**. The only axioms actually encountered in this direct traversal are the standard three. Thus there is no `sorryAx` or user-defined axiom in these consumers' logical closures.

All 156 direct owned declarations pass strict flags. The transitive closure does contain five pre-existing standard declarations with `implemented_by`: `Lean.Name.num`, `Lean.Name.str`, `Lean.Name.anonymous`, `Nat.repr`, and `List.attachWith`. None is unsafe or partial. They are reported, not silently discarded. This review does not assert that every transitive declaration satisfies a no-`implemented_by` policy, and it proposes no exception concerning those five.

The actual loader has exactly the same **5,623** module-to-object selections as the original joint diagnosis. **39,368** pinned inputs, sources, objects, native companions, and metadata paths matched their recorded hashes before and after the successful reader, and were checked again when preparing the report. No old bank, author source, object, or shared policy file was changed. Existing source-compile receipts are inherited evidence; this review independently repeats the native census and extends the logical dependency analysis.

## Exact source and compiler relationship

The local manifest locks Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`). For each of the six affected files, I fetched the **exact official commit's raw source**, then verified byte equality between that content, the original local Mathlib source, the selected earlier source hash, and the joint source snapshot. `six-reference-source-bindings.json` records the official URL, source SHA, fresh main object SHA, and every native family hash. This establishes the stated file/version correspondence without assuming a clean Git checkout.

The main-name classification is:

| Corresponding main declaration | Source and observed logical representation |
| --- | --- |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion.Approximates` | `coinductive`; safe definition using `Lean.Order.lfp_monotone` with reverse implication order. |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion` | Structural recursion on the basis list; safe `List.brecOn` representation. |
| `Tactic.ComputeAsymptotics.BasisExtension.getBasis` | Structural recursion on `BasisExtension`; safe `BasisExtension.brecOn` representation. |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion.const` | Safe logical definition through the mutual construction. |
| `Tactic.ComputeAsymptotics.MultiseriesExpansion.Multiseries.const` | Safe logical definition through the same mutual construction. |
| `_private.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol.0.fastJacobiSymAux` | Source supplies `termination_by a` and decrease proofs; logical definition routes through its unary well-founded construction. |
| `_private.Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol.0.fastJacobiSym` | Source decreases `b / 2`; observed logical value uses `WellFounded.Nat.fix`. |
| `Mathlib.Meta.NormNum.proveJacobiSymOdd` | **Explicit source `partial def`**; observed main declaration is safe opaque, with an `Inhabited.default` value of quoted-expression data and no axioms. This is not a termination proof for the tactic. |
| `Urysohns.CU.approx` | Structural recursion on `Nat`; safe `Nat.brecOn` representation. |

Each exact rejected name is the corresponding main name followed by `._unsafe_rec`; the machine record spells out all nine in full, including private names with the numeric component. The reader separately captured the types, values, constants, kinds, flags, and axiom sets for **all eighteen** declarations. None of the logical main declarations is partial, unsafe, or axiomatic; none has an `implemented_by` attribute. This statement about the logical main declaration must not be confused with the explicit `partial` syntax of the NormNum source.

The installed compiler sources and the previously independently pinned kernel sources are hash-bound in `kernel-compiler-prior-disposition-bindings.json`. Relevant mechanisms at Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` are:

- [`Compiler/Old.lean`](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Compiler/Old.lean#L44): exact generated-name construction.
- [`PreDefinition/Basic.lean`](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Elab/PreDefinition/Basic.lean#L280): executable companions are added with `DefinitionSafety.partial`.
- [`PreDefinition/Main.lean`](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Elab/PreDefinition/Main.lean#L20): a source-level partial definition obtains an opaque inhabited logical declaration and a separate executable companion. The actual NormNum main value and empty axiom set were read, so no `useSorry` path is inferred or assumed.
- [`Compiler/LCNF/ToDecl.lean`](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/Lean/Compiler/LCNF/ToDecl.lean#L19): code generation prefers a companion when present. Therefore absence of an `implemented_by` attribute does **not** mean absence of runtime substitution.
- [`kernel/type_checker.cpp`](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/kernel/type_checker.cpp#L114): safe kernel checking rejects a dependency on a partial declaration. `reference_native_flags_review` also contains an earlier pinned negative boundary test, reused as prior evidence rather than rerun here.

The direct source and object bindings are more specific than these explanatory compiler rules: this recommendation does not authorize arbitrary names matching a suffix or any future compiler-produced declaration.

## Recommendation and limits

If the root elects to issue a disposition, bind **only these nine names**, these six source SHAs, the corresponding exact main/native object families, and this Lean binary. Keep the raw strict FAIL and the special source-level-partial NormNum classification visible. Preserve the existing strict requirements on every newly authored mathematical declaration. Do not fold these into the old ten-name list without an explicit new receipt, and do not infer acceptance for future source revisions or different object families.

The kernel dependency result establishes non-use by the 156 consumers' mathematical type/value expressions. It does not claim that no elaboration tactic ever executed these companions while producing a proof; no execution trace was taken. No runtime termination, compiler equivalence, or global absence-of-partial-code claim is made. The scoped finding permits an informed reference-production decision without treating these companions as mathematical premises or proving a new geometric theorem.

The successful reader emitted no diagnostics. An initial reader parse error concerning a private name's numeric component is preserved at the scope root; reader 02 uses explicit `Name.num`/`Name.str`. It did not trigger a proof-source rebuild. A metadata-only comparison initially included an extra `axioms` field on the original rejection rows; its failed comparison and script are preserved, then corrected by comparing the exact flag projection. Neither is an author mathematical failure.

I am a nonauthor reviewer of this joint reference disposition. I authored some older cusp/PureEnd/Nat-family dependency work; this narrow audit does not independently re-review that mathematical authorship. Root acceptance and any required opposite-owner acceptance remain separate. No whole-hole or S2 conclusion is asserted.
