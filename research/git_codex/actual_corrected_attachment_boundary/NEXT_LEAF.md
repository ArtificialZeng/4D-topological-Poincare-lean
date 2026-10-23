# Exact downstream obligation (not dispatched, not proved)

Use the SAME `CorrectedNext sign count childSign` and new `retainedBoundary`. The desired theorem is:

```lean
∀ n (sign : Fin n → Bool) (count : Fin n → ℕ)
  (childSign : ∀ k, Fin (count k) → Bool)
  (x : CoreFramedTubeBridge.CorrectedNext sign count childSign),
  ∃ e : OpenPartialHomeomorph
      (CoreFramedTubeBridge.CorrectedNext sign count childSign)
      (EuclideanHalfSpace 4),
    x ∈ e.source ∧
    HalfSpaceBoundaryRestriction.Compatible e
      (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign)
```

This is a source-faithful target shape, not yet frozen/typechecked here. Existing canonical raw finite atlas should be transported using exact common coordinates, not rebuilt by copying a large tree. Corrected child collars absorb the full marking twist; actual enlarged parent boundary charts retain all parameters. The unresolved RIM uses a larger parent collar plus the child collar and the existing AttachmentEdgeAtlas.edgeModel; its genuine quotient open-coordinate comparison is not supplied by strict seam1029549eb. Off-trace and interior regions are separate, easier clauses but should not be repeatedly repackaged. After the finite atlas, actual Stage transport still required; C0 does not imply prescribed smooth/framing input for4.4.
