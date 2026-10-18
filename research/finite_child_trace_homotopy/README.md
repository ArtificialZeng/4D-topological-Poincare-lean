# Actual finite-child trace contraction and child-leg Span equivalence

The two proof sources are frozen. The official Lean 4.35.0 author gate passed: both complete sources compiled to fresh objects with empty diagnostics; all 32 public declarations use only the standard three axioms; all 4,975 recursive import-closure source hashes and the recorded configurations remained unchanged. Full evidence is in `evidence/verification.json`; independent review is required before integration. Main canonical321 and the already delivered ZIP are unchanged.

## Exact actual child result

For every index type ι, every `count : ι → ℕ`, and every actual child-sign family,

```lean
FiniteChildTraceHomotopy.traceHomotopy childSign :
  (FiniteChildrenCollarAbsorption.outerMap childSign).Homotopy
    (FiniteChildTraceHomotopy.componentConstants childSign)
```

The source is the entire Sigma-family of full solid tori `Trace count`, and the target is the entire Sigma-family of actual child spaces `Children childSign`. At the final time,

```lean
componentConstants childSign a = ⟨a.1, basepoint (childSign a.1)⟩
```

where `basepoint sign` is the value of the **actual** `FiniteOuterCoordinates.coreDisk sign` at the center of its actual source disk. Each component has its own actual point. The full target is never treated as connected or replaced by one global constant. `traceHomotopy_component` proves that the Sigma index is unchanged at every time.

No finiteness or nonempty-index assumption is needed for this joint homotopy. All child kink counts, including zero, are allowed. An empty family is covered by the same definitions and proofs.

## Actual proof construction

1. `normalHomotopy sign` contracts the normal closed disk by `(1-t) • w`, keeping the outer base sphere coordinate fixed. This starts at the full actual outer marking and ends at its central circle.
2. `diskHomotopy sign` uses the genuine actual finite-kink core disk. Its joint input is `sourceCell.symm ((1-t) • z)`, which stays in the radius-R source disk. Its initial value is identified pointwise with the actual outer central circle by the proved `core_outerCircle` formula; its final value is the actual child basepoint.
3. `outerHomotopy` concatenates these actual joint homotopies. `traceHomotopy` assembles them using the actual product/Sigma distribution homeomorphism and Sigma continuity, so all time and source parameters remain jointly continuous.

The disk filling is consumed as its actual proved continuous map, not added as a nullhomotopy premise or structure field. Neither a generator/framing convention nor an attaching-leg equivalence is assumed.

## Changing the actual child leg

For arbitrary continuous attaching legs and an actual joint homotopy `H : i0.Homotopy i1`,

```lean
HomotopicChildAttachment.spanEquiv H f : Span i0 f ≃ₕ Span i1 f
```

is obtained from the actual cylinder flip, the already verified parent-leg homotopy equivalence, and the inverse flip. It assumes no embedding, cofibration or homotopy equivalence for either leg. The four `spanEquiv_child`, `spanEquiv_parent`, `spanEquiv_symm_child`, and `spanEquiv_symm_parent` formulas exactly preserve the original child B and whole parent P coordinates. The cylinder interiors need not be fixed.

The concrete specialization is

```lean
HomotopicChildAttachment.traceSpanEquiv childSign f :
  Span (FiniteChildrenCollarAbsorption.outerMap childSign) f ≃ₕ
    Span (FiniteChildTraceHomotopy.componentConstants childSign) f
```

for arbitrary `f : C(Trace count,P)`, with four corresponding exact child/parent formulas. This is ready for the separately constructed parent canonical-circle homotopy. This batch does not implement that two-sided consumer, calculate the resulting model's π1, claim a disconnected whole child family is equivalent to a connected parent, prove preferred framing, or finish 4D recognition.

## Verification

```sh
python3 research/finite_child_trace_homotopy/verify.py
```

The script builds both complete sources into fresh `evidence/objects`, then checks all **32** public declarations (22 + 10), using only those fresh research objects and the official stable Lake environment. It records exact frozen proof hashes, actual recursive import-header closure hashes and configuration hashes before and after, compiler commands, complete diagnostics, declaration scans allowing leading whitespace, forbidden-token checks, and unresolved imports. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. Source freeze data and the full declaration list are in `source-freeze.json` and `public-declarations.json`.
