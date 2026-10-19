# CX110-ACTUAL-FORMAL-DERIVATIVE

Owner: Codex author, this directory only; no old source/cache/Git mutation.
Status: exact actual differential producer, not the original stronger proposed
arbitrary-formal-data/old-family matching target.

Primary source: Lashof, Aarhus1970 printed p293 defines `df_t=f_t×f_t`;
p300 identifies the point-germ complexes by evaluating `(t,0,x)`; pp304–306
maintain a homotopy from each actual differential to the given formal data
and use the comparison lemma for TWO fibrations. This does not permit
arbitrary formal F and arbitrary old g to be matched without that relative
formal homotopy/comparison step. The existing local fixed-fibre producer
alone supplies no new-core front agreeing with an arbitrary old g.

Exact first producer, with the ORIGINAL canonical tangent/pullback definitions:

```lean
variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]
  [T2Space (P × M)] [ParacompactSpace (P × M)]

def differential (g : LashofHandleContract.RegularFamily P M Q) :
  BundleMapRepresentative
    (pullback (tangentMicrobundle (E := E) (M := M))
      (ContinuousMap.snd : C(P × M,M)))
    (tangentMicrobundle (E := E) (M := Q)) g.eval
```

For EVERY original pullback point z, its actual map is literally
`(g.eval z.val.1,g.eval (z.val.1.1,z.val.2.2))`. An open source containing the
ENTIRE diagonal section is PRODUCED. The original total local homeomorphism
gives local injectivity charts. A produced locally finite closed cover of
P×M and the existing common-section-neighborhood shrinking force every
point of one retained fibre into one such injectivity chart. No global
slice injectivity, output representative or chosen desired source is input.

Hausdorff/paracompactness is on the parameter×source base, not on target Q;
it is used for the actual subordinate closed cover. For intended compact
cubical parameters and metrizable original manifolds this is a natural
separate topological condition, retained explicitly, not silently inferred.
No dimension, boundaryless or smoothing input is introduced in d itself.

Two compatibility consumers are real consequences, not arbitrary formal
extension certificates:

* Actual g=h on one spatial open O gives literal d(g)=d(h) whenever BOTH
  original physical points are in O. Intersecting the two actual derivative
  sources and these two open conditions produces one common open derivative
  agreement neighbourhood over the entire P×O section.
* With finite-dimensional real Euclidean target and compact P, applying the
  existing canonical fixed-fibre realization to the produced d(g) recovers
  the SAME old actual g on one common open neighbourhood of p for ALL P,
  with actual total regularity and all slice embeddings. This is p300's
  point-germ s∘d identity, not realization of arbitrary formal germs over a
  new handle.

A positive-dimensional test uses M=Bool×ℝ and g(b,x)=x. Both branches map onto
ℝ, so each slice is definitely NOT injective; its total map is a real local
homeomorphism. Actual charts/atlas, noninjectivity and the produced canonical
BundleMapRepresentative are all checked by Lean. No desired differential
certificate is supplied to this test.

Remaining critical input: relative FORMAL homotopy comparison for each handle,
not another global-actual-front wrapper. Canonical HornRepresentativeExtension
already supplies part of the formal restriction-extension machinery; it is
not absent merely because an initial text search missed it. The full handle
comparison/homotopy-equivalence and actual formal-to-relative-front production
are not proved by this d module. S2/B/Lees/Poincare are not concluded. All
inherited author/peer/canonical statuses remain unchanged.
