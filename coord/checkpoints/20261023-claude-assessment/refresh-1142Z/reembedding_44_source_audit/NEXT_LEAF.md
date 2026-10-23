# Proposed smallest actual geometry leaf

This is a **proposed unproved theorem**, not a frozen Lean declaration or a
dispatched proof task. It isolates the first missing local chart used in a
physical-boundary certification of a Stage successor. Root owns the Stage
successor identity and decides assignment. No work on this proof began here.

Use the already defined literal two-block carrier:

```lean
ActualTwoBlockRelativeCollapse.TwoBlock sign childSign k
-- definitionally:
AdjunctionSpace
  (FiniteCorrectedOuterMark.correctedMark childSign)
  (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k)
```

For `n m : ℕ`, `sign : Fin n → Bool`, `childSign : Fin m → Bool`, `k : Fin n`,
and the **original** `a : FiniteKinkPorts.OuterTorus m`, with
`‖(a.2 : GlobalSelfPlumbing.Plane)‖ < GlobalSelfPlumbing.normalRadius`, prove:

```lean
∃ e : OpenPartialHomeomorph
    (ActualTwoBlockRelativeCollapse.TwoBlock sign childSign k)
    (EuclideanSpace ℝ (Fin 4)),
  adjunctionLower
    (i := FiniteCorrectedOuterMark.correctedMark childSign)
    (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k)
    (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k a)
    ∈ e.source
```

This is a chart at an actual **interior point of the full solid-torus seam**.
Neither a successful chart nor an ambient manifold instance is an input.
Keep the exact corrected child marking, parent port, and all normal parameters.
The center circle alone does not cover the required seam interior.

Actual suppliers to read, without rebuilding them:

- `FiniteKinkBoundaryAtlas.lean:13–15`: original block charts compatible with
  `FiniteKinkBoundary.boundarySet`; `:65–82` identifies the physical boundary and
  certifies only topological (`0`) regularity.
- `FiniteChildOuterCollar.lean:72–78,130–145`: actual child outer collar, original
  raw-mark zero formula, open initial strip, and closed collar embedding. Compose
  its parameter with the existing `FiniteCorrectedOuterMark.markingTwist` to keep
  the corrected seam; do not replace the child attachment by the raw one.
- `FiniteCorrectedOuterMark.lean:32–76`: the full twist and pointwise corrected
  product/center formulas, not just range equality.
- Existing actual parent attaching tube and the original block boundary atlas.
  `actual_attaching_core_ndr/source/AttachingCoreNDRTarget.lean:26–32` records
  `originalPositiveTube`; its underlying `ExplicitFiniteGeneratorTubes` geometry
  is a topological supplier. A boundary tube alone does not provide an inward
  four-dimensional collar; that normal extension must actually be proved or
  obtained from an existing exact chart supplier.
- `actual_two_block_relative_collapse/source/TwoBlockCollapseTarget.lean:15–17`:
  original carrier; the existing SDR is not a chart proof.
- Root's Stage-successor identification then transports this local result to
  the original finite Stage; no alternate capped or already-standard handle
  may replace it.

The proof must glue the genuine two inward collar sides at time zero and verify
an open source in this original quotient, not only a setwise image or a closed
neighborhood homeomorphism. If a general collar-gluing theorem already supplies
this exact conclusion, instantiate it and retain the literal seam identity.

The edge case `‖a.2‖ = normalRadius` remains a different half-space chart and
physical-boundary compatibility obligation. Off-seam points use inherited block
charts once the successor incidence is established. After these topological
pieces, smooth transition maps / corner rounding and actual Kirby zero framing
remain unproved. Thus this one chart theorem is a concrete next input, not a
claim that 4.4 can be discharged by local topology alone.
