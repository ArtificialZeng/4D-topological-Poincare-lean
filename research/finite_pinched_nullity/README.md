# Actual finite whole-map nullity

All five Lean sources and their manifest are frozen. No canonical source or earlier frozen research was edited. Exact SHA-256 values and the **62** public declarations split (17 + 9 + 24 + 11 + 1) are recorded in `source-freeze.json`. This batch imports the canonical finite-circle, actual finite children, and positive-generator modules; it does not load duplicate short-name copies of those canonical proofs.

## Endpoints

For any natural `n`, arbitrary topological target `Y`, and actual continuous map
`f : C(FiniteKinkCoreGraph.PinchedInterval n,Y)`, the theorem

```lean
Poincare4D.FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic
  (f : C(FiniteKinkCoreGraph.PinchedInterval n,Y))
  (hnull : ∀ k : Fin n,
    (f.comp (FiniteKinkFundamentalGroup.pinchedCircle n k)).Nullhomotopic) :
  f.Nullhomotopic
```

constructs whole-map nullity on the complete actual finite-pair interval quotient. No fundamental-group, CW, supplied graph contraction, or target connectivity hypothesis is used. The actual circle maps have the computed positive true-to-false source parameter `4*k−1+2*t`.

The concrete consumer is

```lean
Poincare4D.FiniteKinkActualChildren.parentInclusion_nullhomotopic
  (parentSign : Fin n → Bool) (count : Fin n → ℕ)
  (childSign : ∀ k, Fin (count k) → Bool) :
  (Poincare4D.FiniteKinkActualChildren.parentInclusion
    parentSign count childSign).Nullhomotopic
```

Every circle-nullity premise is proved by the existing actual child-core disk fillings, using the exact whole-circle factorization of the actual plumbing homotopy equivalence. The entire parent map is then recovered with the proved inverse-composite homotopy. There is no circle-nullity or generation hypothesis on this concrete theorem.

## Construction, with all source points retained

1. **`FiniteIntervalCollapse.lean`.** The real interval for the kth circle is `[4*k−1,4*k+1]`. The actual real map
   `lastFold n s = min s (4*n−1) + max (s−(4*n+1)) 0`
   collapses that final interval, fixes the left part, and translates the right part by `−2`. `collapse 0 = id` and `collapse (n+1) = collapse n ∘ lastFold n`. Induction proves that each circle interval is constant and that equality of any two collapsed values implies either equality of the original points or membership in one and the same actual circle interval. Previous intervals lie strictly before the final one; their complete inverse images are controlled in the fiber proof.
2. **`CollapsedIntervalQuotient.lean`.** Restricting that continuous map to the full original `AxisInterval n` gives a genuine compact-to-Hausdorff quotient map onto its real range. That range is nonempty and preconnected, hence convex in the real line and contractible. The actual quotient map from `PinchedInterval n` is constructed by proving the actual finite endpoint-pair equations. No contractible range or map factorization is supplied as a field.
3. **`FiniteLoopMotion.lean`.** A finite closed cover of time times the whole source interval has one piece for each closed circle interval and a single closed piece consisting of all bridges, tails, and loop endpoints. The latter may be disconnected; closed-cover pasting does not require it to be connected. Nullhomotopy of each actual circle yields an endpoint-fixed path homotopy via the existing proved free-loop/based-path equivalence. The bridges and both complete outer tails retain the original map. Both endpoint joins are checked, distinct loop pieces are disjoint, and every original identified pair has equal values at every time. All pieces are actual continuous maps, so finite closed-cover pasting proves joint continuity.
4. **`FinitePinchedNullity.lean`.** The joint motion descends through the actual source quotient. Time zero is exactly `f`. Time one is constant on every complete circle interval, so the proved real collapse fiber classification gives an actual continuous factor through `CollapsedRange n`. Contracting this actual real range contracts the whole terminal map; concatenating with the joint motion contracts `f`.
5. **`FiniteKinkChildrenNullhomotopy.lean`.** The generic theorem is applied to the actual parent inclusion composed with the actual inverse plumbing/interval equivalence. Each whole-circle equality is `actual_circle_factorization`; each nullhomotopy is the actual child disk filling. The inverse-composite homotopy restores the original whole parent map with the correct direction.

The `n=0` case is included by the same proof. There are no loop indices, the closed bridge piece is the full interval, `collapse 0` is the identity, and its real image includes the full original tails. No inhabitant of `Fin 0` or extra nonemptiness premise is introduced. Each actual child's count may independently be zero as well.

## Verification

Reproduce from the workspace root:

```sh
python3 research/finite_pinched_nullity/verify.py
```

The official Lean 4.35.0 toolchain is used from `stable435/formal`. Every entire source is recompiled in dependency order into fresh `evidence/objects`, ahead of the actual official Lake environment, and every public declaration (including instances and declaration lines with leading whitespace) is queried in `evidence/AxiomAudit.lean`. The actual import-header source closure and relevant configuration files are hashed before and after, and forbidden proof placeholders and unresolved imports are rejected.

The final author result is **PASS** in `evidence/verification.json`: all five entire-source fresh-object checks have empty diagnostics, all 62 public declarations use only `{propext, Classical.choice, Quot.sound}`, the complete 5140-source import-header closure and recorded configurations are unchanged, forbidden proof tokens and unresolved imports are zero. This is an author check, not independent peer review. The root agent will independently audit this frozen batch before canonical promotion. Import-only promotion should retain byte-identical mathematical proof bodies and receive a separate integration gate.

## Limits

This proves the entire actual parent map nullhomotopic after the actual finite family of independently sized children is attached. It does not assert that the resulting `Next` space is simply connected or contractible: the children's own later generators can remain. It does not construct a general infinite Casson tree, prove the attached space has the required manifold charts, identify a preferred zero framing, establish relative Casson-handle standardness, or complete four-dimensional recognition. Those are separate obligations.
