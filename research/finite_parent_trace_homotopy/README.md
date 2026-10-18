# Actual full parent-trace homotopy

Frozen proof: `FiniteParentTraceHomotopy.lean`, SHA256 `a9267b407bcfce945b62b916c8d7786721a6b0ccd25aa88755e020f020023d70`. Official Lean 4.35.0 author gate **PASS**: one complete fresh-source compilation with empty diagnostics, all 17 public declarations use only `propext`, `Classical.choice`, `Quot.sound`, 5164 recursive import-header source files and 5200 total source/configuration/provenance hashes unchanged. No forbidden token or unresolved import. Machine evidence is `evidence/verification.json`; an independent peer review is still required. The status text in `source-freeze.json` records freeze time; the final verification JSON records the completed gate.

Namespace: `Poincare4D.FiniteParentTraceHomotopy`.

## Exact inputs and outputs

For arbitrary `n : Nat`, actual parent signs `sign : Fin n → Bool`, and independently varying child kink counts `count : Fin n → Nat`:

```lean
traceHomotopy sign count :
  (FiniteKinkParentReplacement.pinchedMark sign
    (FiniteKinkActualChildren.markedParent sign count)).Homotopy
      (canonicalMark count)
```

This is a **single jointly continuous homotopy on the entire dependent Sigma of closed solid tori**, not just their central circles or a statement about fundamental-group classes. The terminal map is exact:

```lean
canonicalMark count a =
  FiniteKinkFundamentalGroup.pinchedCircle n a.1
    (FiniteOuterCoordinates.circleCoordinate (count a.1) a.2.1)
```

It retains the actual circle angle and forgets the entire normal disk. `canonicalMark_interval` identifies this value, for every normal-disk point, with the explicit positive representative `quotientMap n (parameterPoint n k t)` when the base angle is the actual inverse circle coordinate of `t`.

## Proof construction

- `projection_inclusion` proves a strict left-inverse equality on the **whole** literal pinched interval by the actual core and real-graph strong retractions. Together with the existing exact `actual_circle_factorization`, this gives `projection_canonicalCircle`, including orientation and parameter, as an equality of entire circle maps.
- `normalContraction` is the actual convex linear contraction of the full closed normal disk. `tubeContraction` applies the actual attaching tube map to that contraction; its final face is exactly the actual tube center by `attachMap_core`.
- `centerHomotopy` selects one complete continuous circle homotopy from the already proved positive free-homotopy theorem for each discrete kink index. It does not select unrelated homotopies pointwise in circle angle or time. `componentHomotopy` precomposes that homotopy with the actual base circle coordinate and postcomposes with the actual projection.
- `traceHomotopy` assembles these component homotopies through the actual product/Sigma homeomorphism. Its continuity is joint in time, angle, and normal disk. Empty `Fin 0` gives an empty trace with the same formulas; no artificial generator or nonempty-index condition is introduced.
- `normalizedEquiv sign count childSign` consumes this genuine parent-leg homotopy in canonical `HomotopicParentAttachment.spanEquiv`, giving a comparison from the actual `FiniteKinkParentReplacement.PinchedModel` to the span with parent leg `canonicalMark count`. It is the parent-leg comparison only; it does not redo the separate child-leg normalization or combine the two consumers.

## Scope

The circle homotopy is free; no common fixed basepoint or based equality is asserted. In the Span comparison the original child and entire pinched parent are preserved, while the mapping-cylinder interior may move, as in the proved general theorem. There is no zero-framing, standardness, target simple-connectivity, target contractibility, or final Poincare input or conclusion here.

All imported proofs are canonical321 modules; no raw duplicate of a canonical namespace is loaded. No canonical or previously frozen source was edited. Reproduce the author gate from the workspace root:

```sh
python3 research/finite_parent_trace_homotopy/verify.py
```
