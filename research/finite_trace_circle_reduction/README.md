# Actual finite trace-circle reduction

The two proof sources are frozen and the official Lean 4.35.0 **author** gate passed: both complete sources and their two separately reviewed raw dependencies were recompiled to fresh objects with empty diagnostics. All **49 new public declarations** use only `propext`, `Classical.choice`, and `Quot.sound`. All **5167** actual recursive import-header source hashes and **5205** total source/configuration/provenance hashes were unchanged; no forbidden token or unresolved import occurred. An independent review is required before integration. The machine record is `evidence/verification.json`; frozen hashes are in `source-freeze.json`.

| New source | SHA256 | Public declarations |
| --- | --- | ---: |
| `TraceSpanReduction.lean` | `50a01aafc8e067c59835e52d60a65c186400250cc52524557562467f6a45d531` | 25 |
| `FiniteTraceCircleReduction.lean` | `454751865f317cc5556eedcd6377f18fbab5334cd2e408bb91ddff007ed71174` | 24 |

## Exact actual theorem

Namespace `Poincare4D.FiniteTraceCircleReduction`, with arbitrary `n`, `count : Fin n → Nat`, and independently varying `sign : ∀ k, Fin (count k) → Bool`:

```lean
spanEquiv count sign :
  Span (FiniteChildTraceHomotopy.componentConstants sign)
    (FiniteParentTraceHomotopy.canonicalMark count) ≃ₕ
  Span (circleChild count sign) (circleParent n)
```

Here `CircleTrace n := Σ k : Fin n, loopCircle`. The smaller legs are actual continuous maps: `circleChild` is the displayed point in the corresponding actual child, and `circleParent` is precisely `FiniteKinkFundamentalGroup.pinchedCircle n k`, with the previously proved increasing true-to-false parameter. No free-group class or target homotopy type is substituted for these maps.

`circleProjection count` retains the kink index and applies the genuine `FiniteOuterCoordinates.circleCoordinate` to the base circle. `zeroSection count` uses the inverse circle coordinate and the actual zero normal vector. `projection_section` proves projection-after-section strictly equals the identity. `radialTraceHomotopy` is one continuous homotopy from the identity on the entire Sigma of closed solid tori to section-after-projection. `projection_radial` proves fiber preservation at every time; `radial_fixed_section` proves that the entire zero section is fixed.

`child_pullback` and `parent_pullback` identify the larger legs exactly with pullbacks of the smaller legs. Thus both actual normalized legs are unchanged along the full normal radial homotopy. The result includes `n = 0` and zero-valued child counts without nonemptiness assumptions.

## Actual quotient construction

`TraceSpanReduction` provides a generic explicit construction, not a general ordinary-pushout invariance axiom. Its inputs are continuous projection and section maps, their strict section equation, a genuine jointly continuous homotopy from identity to section-after-projection, and the precise fiber-preservation equation. The finite module derives every one of these inputs from actual coordinates.

The trace map first descends `(a,t) ↦ (q a,t)` through the genuine mapping-cylinder quotient, keeping the original child pointwise. It then descends through the second adjunction, keeping the entire original parent pointwise. Both directed seam relations are checked. The section defines the reverse map in the same way. Projection-after-section makes the smaller-span composite **strictly** the identity.

For the other composite, the trace radial homotopy descends through both quotients using canonical `ParametricAdjunction.desc`. The initial representative is the identity, and the final representative is section-after-projection. Both the child seam at cylinder time zero and the parent seam at cylinder time one are unchanged because the trace homotopy lies in projection fibers. Joint continuity uses the actual product quotient with the unit interval, rather than separately chosen pointwise homotopies. `deformation` is a `HomotopyRel` fixed on the union of the entire original child image and entire parent image.

The finite `spanEquiv_product` and `spanEquiv_symm_product` display projection and zero-section formulas with the **same cylinder parameter**. Four further formulas preserve original children and parent in both directions. `radialDeformation_product` computes the actual inverse homotopy with radial trace motion and unchanged cylinder time.

## Scope and verification provenance

This reduces the full trace in the already normalized double-cylinder model. It does not repeat the separate actual-Next-to-normalized-Span consumer, replace the child blocks by points, give a homeomorphism of the original attachment, prove required zero framing, recognize a standard handle, or finish the Poincare theorem. The previous parent-circle homotopy is free and is not converted to a fixed-basepoint equality here.

The raw frozen dependencies `FiniteChildTraceHomotopy.lean` and `FiniteParentTraceHomotopy.lean` were independently reviewed before this author gate and were additionally recompiled to this batch's fresh objects. Their two-source compilation count is recorded separately from the new two sources and 49 queries. The checker asserts that canonical duplicates of those two raw module namespaces do not also occur in the actual import closure. No frozen dependency, canonical source, old evidence, or delivered ZIP was modified.

Replay from the workspace root:

```sh
python3 research/finite_trace_circle_reduction/verify.py
```

This compiles the two dependencies, then the two new sources, then all 49 public axiom queries, using only this batch's fresh objects followed by the stable canonical Lake environment. It records exact commands, declaration names (including leading whitespace), actual recursive import headers, complete package configuration/provenance hashes before and after, frozen source matching, forbidden-token and unresolved-import checks. Fresh object identities are also recorded in `evidence/fresh-object-hashes.json`.
