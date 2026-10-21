# LEAD-014 leaf selection and semantic limit

Parent checkpoint: LEAD-010, leader-provided commit `6985f7782`.
Chosen node: **T.circle + continuous filling and normalized framing obstruction**.
This is a first local subleaf of preferred candidate T, not the entire framed
immersed Whitney-disk existence theorem.

Available now: actual W02 four-manifold components, connected-image
factorization, interval and circle topology, simply-connected loop contraction,
nullhomotopy-to-closed-disk extension, and the actual circle fundamental group.
They need neither the undefined normalized presentation N nor Casson
standardness. The general relative immersed-filling producers inspected in
`core_reembedding/ContinuousWhitneyFilling.lean` and
`SimultaneousWhitneyPosition.lean` require a Euclidean-chart filling with a
protected smooth immersed collar. Their signatures cannot consume an arbitrary
continuous filling in a multi-chart actual working manifold directly.

The exact edge removed is:

```text
CleanArcPair of original full-level points
  -> both whole arcs lie in ONE component of their shared endpoint [constructed]
  + ActualWorkingComponentSC of THAT component [explicit unresolved G premise]
  -> closed embedded circle with the exact two arc traces and exact union image
  -> continuous closed disk, boundary exactly that circle, in THAT SAME component
```

The downstream compiled consumer is
`Poincare4D.ActualWhitneyCircle.actual_component_whitney_circle_core`.
It uses the previous actual W02 environment supplier and the new frozen raw
target. Its named missing G input is exactly
`Poincare4D.ActualWhitneyCircle.ActualWorkingComponentSC U g c v₀`.
It never transfers SC from the five-dimensional W to its level/component.

For a specified normalized Whitney section in a specified oriented normal
trivialization, the framing edge removed is exactly
`BoundaryFrameExtends γ ↔ γ.Nullhomotopic`. Constant sections extend; the
identity circle section does not. This is an extension obstruction criterion,
not a computation of a given Whitney section's relative Euler number and not
a proof that its obstruction vanishes.

Still OPEN: choose clean sheet arcs from an arbitrary opposite-sign pair of
actual generic transverse intersections; certify their local flatness and
prescribed normal/sheet boundary germ; turn the continuous disk into a generic
immersed disk in the actual manifold relative to that germ; construct its
normal bundle/trivialization, identify its Whitney section and Euler integer,
and perform any necessary controlled twists. No immersed disk or clean disk is
assumed/claimed by renaming a continuous filling. No inference to the existing
Euclidean relative general-position theorem is claimed until the actual chart
and protected-collar adapter is supplied.

This scope does not implement W11 cancellation, PRT goodness for arbitrary
height-1.5 capped gropes, DET, or W12. Claude's CL-Q-CORE is untouched.
