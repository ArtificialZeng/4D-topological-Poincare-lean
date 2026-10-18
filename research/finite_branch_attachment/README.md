# Finite actual marked child attachment

`FiniteMarkedAttachment.lean` is frozen at
`06ca02c702f29b8fd46fba9bcdcba00dac0639fdaff33638e9670e54a4a20b91`.
Namespace: `Poincare4D.FiniteMarkedAttachment`.

For an arbitrary finite index type `ι`, actual signed child blocks
`GlobalSelfPlumbing.Space (sign i)`, an actual topological parent `P`, and
continuous maps `f i : C(OuterTorus, P)`, it constructs the literal ordinary
adjunction

```lean
Trace ι = Σ i : ι, OuterTorus
Children sign = Σ i : ι, GlobalSelfPlumbing.Space (sign i)
childMark sign (i,a) = (i, outerMark (sign i) a)
parentMark f (i,a) = f i a
Space sign f = AdjunctionSpace (childMark sign) (parentMark f)
```

The topology is the existing quotient topology. No stage topology, atlas,
manifold, generator, framing, or standardness conclusion is stored as a field.

Individual attaching-map injectivity and pairwise disjoint actual ranges
prove the total attaching map injective. From the finite compact actual
traces and continuous maps it derives:

- Compactness when the parent is compact, and Hausdorffness when the parent
  is Hausdorff and the attaching maps have those injectivity/disjointness
  properties.
- Closed embeddings of the entire parent, the disjoint sum of all children,
  and every individual child; different child images are disjoint.
- Exact actual attaching coherence and coverage of the whole quotient.
- For every open old region `U` disjoint from **all** attaching loci, the
  actual old inclusion restricted to `U` is an open embedding.
- For every arbitrary subset `S : Set U`, the **full** disjoint-sum quotient
  preimage of its image is exactly `Sum.inr '' (Subtype.val '' S)`. No child
  representatives or extra old representatives are omitted.

The latter two claims do not require the finite separation hypotheses: they
follow directly from the injective actual child marking and full quotient
representative classification. They preserve genuine unused neighborhoods
when several children are attached simultaneously.

This is a finite-family quotient theorem, not a completed finite Casson tree.
It intentionally accepts arbitrary actual disjoint attaching families so a
future multi-kink block can be connected without assuming a manifold atlas
or standardness. The present canonical one-kink block has only one proved
generator. Parallel disjoint copies of its single tube are **not** independent
kink generators; the abandoned unverified exploratory draft is retained only
under `archive/` and is excluded from all formal imports and integration.
The separate `research/two_kink_ports` batch starts the genuine four-distinct-
port geometry instead.

## Verification

`python3 research/finite_branch_attachment/verify.py` fresh-compiles the entire
source under official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with empty diagnostics. All **23**
explicit public declarations were queried: only the standard axioms `propext`,
`Classical.choice`, `Quot.sound`, and no `sorryAx`. All **8,718** recursively
resolved source hashes are unchanged. The author gate is PASS; exact commands,
queries, raw logs and manifests are in `evidence/verification.json` and its
neighboring files. No canonical or reference proof was modified.
