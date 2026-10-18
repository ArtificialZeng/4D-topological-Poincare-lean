# Independent audit of the actual global plumbing circle equivalence

Source: `formal435/Poincare4D/GlobalPlumbingCircle.lean`, namespace
`Poincare4D.GlobalPlumbingCircle`. The source is read without modification.
The frozen hash, independent direct-source check and selected-axiom
results are recorded in `global_plumbing_circle_audit/verification.json`.

Frozen SHA256:
`d2fd9bc7b16b0f3a78f50db4696696572ce2cf70b5a801f3b703d62d5467e482`.
The independent direct-source command
`lake env lean Poincare4D/GlobalPlumbingCircle.lean` returned exit 0
with an empty diagnostic log, hence zero warnings. A separate audit of
the four endpoints `markedCircle_isClosedEmbedding`,
`homotopyEquivCircle`, `homotopyEquivCircle_symm_apply`, and
`nullhomotopic_of_markedCircle_comp` returned exit 0 and reported only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
Raw logs and the audit source are in `global_plumbing_circle_audit/`.

## Mathematical conclusion

No substantive semantic defect was found. The module proves that the
actual compact raw global signed plumbing quotient has the homotopy
type of its actual embedded double-point connector circle. The inverse
map in this equivalence is the actual marked circle in the original
global quotient. A continuous map out of that entire quotient is
nullhomotopic whenever its composite with that actual circle is
nullhomotopic. There is no supplied group-generation, retraction or
homotopy-equivalence field for the global space.

## Actual maps and composition

`CoreImage negative` is the range of the previously constructed actual
`GlobalPlumbingCore.core negative : closedBall(0:ℂ,3) → Space negative`.
`coreInclusion` is its actual subtype inclusion. `markedCircle` is this
inclusion composed with the circle constructed by mapping the source
segment between the two actual hole centers and identifying its
endpoints. Thus it is not a separately chosen abstract generator.

`markedCircle_isClosedEmbedding` composes the proved embedded circle in
that actual core image with the closed subtype inclusion of the compact
core image. This is a closed embedding into the whole original quotient.

`homotopyEquivCircle` composes two already proved geometric results:

```text
actual global Space
  ≃ₕ actual core image                 (actual global strong deformation)
  ≃ₕ actual marked connector circle.  (actual compact convex pinched disk)
```

The first result uses the descended actual local-axis/outside-normal
homotopy and the proved equality of its target with the actual global
core image. The second is applied to the actual source disk, actual
continuous surjection, actual distinct hole centers and proved exact
double-fiber theorem. Its input `pinchData` does not assume a desired
circle equivalence. `homotopyEquivCircle_symm_apply` is an exact pointwise
identity, by definitional equality: the inverse is `markedCircle`, not
merely a map known to be homotopic to some generator.

## Nullhomotopy of an entire-space map

For arbitrary topological `Y` and `F : C(Space negative,Y)`, the only
extra hypothesis in `nullhomotopic_of_markedCircle_comp` is the actual
nullhomotopy of `F ∘ markedCircle`. The proof first uses the actual
pinched-disk circle retraction to prove that `F` restricted to the
actual core image is nullhomotopic. Composing that nullhomotopy with
the actual global retraction gives nullity of `F ∘ inclusion ∘ retraction`.
The actual global deformation runs from the identity to
`inclusion ∘ retraction`, so postcomposing it with `F` and then
concatenating these homotopies proves `F` itself is nullhomotopic.
The endpoints and the direction of both homotopies match. No target
separation, group structure or homotopy-group generation assertion is
silently used. A later actual child-core filling can discharge the
circle-nullhomotopy hypothesis.

## Scope

The result is about the homotopy type of the constructed compact raw
quotient and its actual marked circle. It does not prove that this
space is a rounded smooth four-manifold, identify it with a source
kinky-handle framed pair or a regular neighborhood of the polynomial
disk, identify a global zero framing, or establish a `S¹ × D³` homeomorphism.
It also does not build an infinite Casson tower or prove its Euclidean
interior. A homotopy equivalence with a circle is not substituted for
any of those statements.
