# CX102-COMPRESSION — actual source compression for index two

Owner: Codex root. Source: Lashof Aarhus1970 pp312–317 original attaching-neighborhood reduction; exact constructive template from accepted p1 source compression, proof commit16a5af57 as inherited in CX-101-SPATIAL/c54011de. Current two-block geometry is frozen independently in two_handle_geometry, internal root fresh2/all82PASS; opposite-engineer acceptance remains pending.

Literal Space=Euclidean2×Euclidean2, core=D2×D2 and attaching=S1×D2 from TwoHandleGeometry are unchanged. Exact theorem:

```lean
theorem LashofTwoHandleCompression.exists_collar_compression
  (V : TopologicalSpace.Opens Space) (hV : attaching ⊆ V) :
  ∃ e : Space ≃ₜ Space,
    e '' core = core ∧
    (∀ x ∈ attaching,e x=x) ∧
    MapsTo e (expanded : Set Space) expanded ∧
    MapsTo e (collar : Set Space) V
```

Actual radial side and free deformations, compact closed collar and tube lemma produce one strictly positive compression parameter. The c=0 limit need not be a homeomorphism; only the actual selected c>0 is used as e. The whole core is preserved setwise, not claimed pointwise in its interior. Attaching is fixed pointwise; expanded is mapped into itself, not falsely asserted onto. No compression or regular-family lifting input. Consumer: pull the original p2 common germ to the fixed collar, then restore an actual future full model extension; no such extension is assumed proved here.

Scope: research/git_codex/two_handle_compression/ only. Status: development source compile PASS; fresh/all-owned and independent review still pending. Source/compile failure from attempt01 preserved. Git SHA pending proof commit.
