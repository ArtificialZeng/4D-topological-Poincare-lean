# Recenter an existing regular tube without changing its set

`AnchoredTubeRecenter.exists_recentered` constructs an actual `RegularRayChart M k` centered at the original specified point q, preserving both the entire tube and the whole ambient chart range. It assumes only `TopologicalSpace M`, an existing regular ray chart r, and membership of q in the positive halfspace image. In particular it requires no contractibility, metric, manifold structure, desired new chart, fitted coordinate change, or supplied homeomorphism.

The 88-line source is `sources/AnchoredTubeRecenter.lean`, SHA-256 `c51b2eb993a87492c5f3c160e6a0802204d8de2ec151cdbdd2cbaa934fd6a540`. Its exact main signature is:

```lean
theorem AnchoredTubeRecenter.exists_recentered
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    (r : RegularRayChart M k) {q : M}
    (hq : q ∈ r.F '' {p : ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.1}) :
    ∃ r' : RegularRayChart M k,
      r'.center = q ∧ r'.tube = r.tube ∧ Set.range r'.F = Set.range r.F
```

Given q=r.F(a,b), a>0, `modelNormalize` is the product of the multiplication homeomorphism t↦a*t and the translation homeomorphism x↦x+b. Its inverse is (s,y)↦(a⁻¹*s,y-b). The source proves that the model map preserves membership of the **whole** closed halfspace in both directions, then constructs its actual subtype homeomorphism `halfNormalize`.

`recentered r ha b` has F'=r.F∘modelNormalize and the explicit new ray t↦r.F(a*(1+t),b). Its open embedding is a genuine composition of open embeddings. Its `properHalf` is the composition of the original proper halfspace restriction with `halfNormalize.isProperMap`. The axis equality is checked in the structure construction. The center equality uses a*1=a and 0+b=b. Surjectivity of the whole-space and halfspace homeomorphisms proves the two set equalities, without pointwise-fit assumptions.

The statement has a direct nonvacuous specialization for every supplied r: q=r.F(2,0) lies in its positive image. F-injectivity shows this point differs from r.center=r.F(1,0). Thus the construction can actually change the center while leaving the tube set fixed. This is a semantic specialization of the general compiled theorem, not an additional separately compiled fixture.

## Source and build provenance

The sole target import is the unchanged DeepSeek module `AnchoredTubeGeometry`. Its 2438-line source is bound to SHA `d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`, captured at Git tree `1f1cc671500571caf3f2cef82695e11c81b99d0f` (also unchanged at the reviewed P309 tree). The actual definitions used are RegularRayChart:555, tube:570, and center:606. HalfSpace is the original TubeAssembly definition `{p | 0 ≤ p.1}` at line 1063. All credit for those definitions and their prior proofs remains with their authors; this module constructs their actual required fields.

The inherited source/main bank is exclusively `../deepseek_ds006_peer/gate_01/evidence/objects`, whose independent review freeze is `e9757533630c300ab912b42207281f6a6009c2893021b317a990dec383dc39e5`. The formal gate builds a new own prefix from its bound source/main pairs and available companion files. It never loads a target from the author development attempt or a DeepSeek live mixed cache. Earlier broad DS001 semantics are not reaccepted on the basis of module counts.

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled the entire source into an initially absent target object. Both the development attempt and the separate formal source build completed with **zero diagnostics**. No Lean failure occurred.

The formal native audit includes all **15** owned declarations: 9 ordinary public declarations and 6 generated internal declarations, with 0 private declarations. It rejects axioms, unsafe/partial declarations and implemented_by replacements; every owned declaration's transitive axioms are contained in `propext`, `Classical.choice`, `Quot.sound`.

Actual import discovery found **5,583** modules: 1 newly compiled target and 5,582 inherited modules. The available bank contains 6,370 inherited source/main pairs; availability is not confused with actual loading. The evidence records 30,789 available native companion bindings, 37,159 read-only aliases, and 43,567 pre/post hash controls. All controls are unchanged. Actual loaded lexical source paths and main objects were postchecked individually. The fresh object SHA is `8ce6d1c73d38856df1352c09d0cee17b99be9aec8bc0efa2fd79d9f640fb3290`.

This is an **AUTHOR** proof gate, pending the root's independent review. The source, runner, exact audit reader, commands, diagnostics, declaration list, actual loader, source/object pairs, companion bindings and hashes are retained under this scope. No Git mutations or changes outside this new scope were made.

## Intended consumer and limits

After a genuine growth theorem puts an original point q in a new chart's positive image, this normalization centers that same chart at q without losing any tube containment or the whole chart range. It supplies the center normalization needed by a subsequent consumer.

The ray is newly defined; no equality with an originally prescribed ray is asserted. Nor does recentering identify a previously prescribed disk with the new chart's model disk. The theorem retains an existing actual RegularRayChart as input and produces no initial tube on an arbitrary manifold, family disjointness/local finiteness, countable assembly, smoothing result or Poincaré theorem.
