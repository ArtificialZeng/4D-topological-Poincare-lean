# Actual p2 original-source restoration — precise conditional target

Owner: Codex / supported_avoidance. No Git or old-source changes. Original target:
LashofHandleContract.lean:206–218 (Lashof Aarhus pp.312–317), replacing only the
literal p1 D¹×D³ physical handle by TwoHandleGeometry's D²×D² in its SAME Space.
This module does NOT prove p2 model-family extension, full B, S2 or Poincare.

Space = (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)).
expanded = {x | ‖x.1‖<2 ∧ ‖x.2‖<2}; core uses ≤1,≤1;
attaching = {x | ‖x.1‖=1 ∧ ‖x.2‖≤1}; collar additionally ‖x.1‖>1/2;
outerAttaching additionally ‖x.1‖>1. These are the existing physical objects.
Cube/front and RegularFamily/AgreeNear are the original contract definitions.
There is no extra fibrewise, global or total injectivity premise.

```lean
def CubicalIndexTwoHandleInput : Prop :=
  ∀ k (U : Opens Space), (U : Set Space) ⊆ expanded → outerAttaching ⊆ U →
  ∀ (f : RegularFamily (Cube k) expanded Space)
    (g : RegularFamily (Cube k × unitInterval) U Space),
    AgreeNear attaching f.eval (g.along (front k)) →
    ∃ (N : Opens Space) (_ : core ⊆ N) (hNE : (N : Set Space) ⊆ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Space),
      (∀ p x, F.eval ((p,0),x) = f.eval (p,⟨x.val,hNE x.property⟩)) ∧
      AgreeNear attaching F.eval g.eval
```

First actual producer: from the original arbitrary common attaching germ, use
accepted exists_collar_compression to obtain ONE actual e:Space≃ₜSpace,
e''core=core, e fixes all attaching points, e(expanded)⊆expanded and
 e(collar)⊆U, with the two pulled-back original families equal on the WHOLE
front × collar. Target Q can be arbitrary topological; actual p2 target is Space.
Generic SourceOpenTransport proves full total regularity of both pullbacks.

Second actual producer: given any later model extension F on N⊃core, restore
with the SAME e, on the genuine open image e''N. Preserve the entire original
front and a real common open attaching witness for the SAME original g.
No source germ or parameter value is replaced by a fresh unrelated choice.

Final theorem has the entire model-family-extension statement as explicit hmodel
and proves hmodel → CubicalIndexTwoHandleInput. It supplies the actual compression
and restoration, not hmodel. An inclusion-family witness with U=collar verifies
all raw hypotheses are inhabited; attaching_nonempty in the reused geometry
shows this is not an empty-set-only example.

Dependency identity: geometry/compression were built against the original FLAT
LashofHandleContract module. Reuse FlatSourceOpenTransport with that same contract
identity; do not also import the qualified canonical twin. These old transport
compatibility/cache prerequisites are reused with exact hashes, not rebuilt or
upgraded to reciprocal acceptance. The fresh compression prerequisite is its
independent two_handle_compression_peer/evidence/objects, not author development.
