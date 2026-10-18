# Complete atlas on the actual one-step attachment

`ActualAttachmentAtlas.lean` constructs a complete four-dimensional
topological half-space atlas on the **actual ordinary adjunction**
`ActualPlumbingAttachment.Next parentSign childSign`.

The final declarations, in `Poincare4D.ActualAttachmentAtlas`, are:

```
exists_chart p c q :
  ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c)
      (EuclideanHalfSpace 4), q ∈ e.source

chartedSpace p c :
  ChartedSpace (EuclideanHalfSpace 4) (ActualPlumbingAttachment.Next p c)

secondCountableSpace p c :
  SecondCountableTopology (ActualPlumbingAttachment.Next p c)

isManifold_zero p c :
  letI := chartedSpace p c
  IsManifold (𝓡∂ 4) 0 (ActualPlumbingAttachment.Next p c)
```

They have no extra chart, coverage, manifold, tube, or edge-comparison
hypothesis. The existing ordinary-quotient topology is unchanged.

Coverage is derived from the actual quotient-point classification in
`ActualAttachmentOffTrace.point_cases`:

* On each open branch away from the attaching mark, pull back an already
  proved complete compact-plumbing chart through the open complement
  inclusion, then transport it through the actual off-trace open embedding
  into the attachment. This covers the entire away portions, including
  local cores, retained outer collars, both old single boundary faces,
  disk centers, old radius-two seams, and old corners.
* On the actual attaching trace, the original closed normal-disk bound
  yields either `‖normal‖ < r` or `‖normal‖ = r`. The first case uses the
  actual Cartesian interior-seam neighborhood; its Euclidean chart is
  converted to the strict interior of the standard half-space using the
  proved `InteriorHalfSpace.modelEmbedding`. In particular normal zero
  is covered.
* The equality case uses the actual polar edge neighborhood, whose open
  local domain lies in the already proved genuine `EdgeFour` quotient.
  The explicit `AttachmentEdgeAtlas.edgeModel` gives the standard H4 chart.

`transportChart` uses actual open partial homeomorphism composition and
`lift_openEmbedding`; its common source is nonempty only to define arbitrary
values outside the relevant partial-homeomorphism domains. Each coverage
proof derives this nonemptiness from the very point being covered. No global
nonemptiness or local inverse is added to the geometric inputs.

`chosenChart` selects one of these proved charts at every point. Its range
is the atlas, so coverage is not stored as an unproved field. Existing
compactness of the actual attachment and the constructed atlas imply second
countability through `ChartedSpace.secondCountable_of_sigmaCompact`.
The manifold instance is at regularity **zero**. No smoothness of the
square-root corner flattening or positive differentiability is claimed.

This establishes the one-step attachment result. It does not yet build
charts on all stages of the finite actual tower: that induction must still
transport the actual last-child open neighborhood and preserve its boundary
and collar coordinates. It does not assert required zero framing, an
infinite-stage Casson-handle manifold, or the final Poincaré theorem.

All previous research and main sources stay frozen. Run `python3 verify.py`
for the official Lean 4.35.0 full-source elaboration, all explicit public
axiom queries, and before/after hashes of recursively resolved source
dependencies. Commands, declarations, logs, hashes, source SHA256, and results
are in `evidence/verification.json`. The gate requires zero diagnostics,
no `sorryAx`, and only `propext`, `Classical.choice`, `Quot.sound`.
