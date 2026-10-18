# Actual attaching-core disk filling

`formal435/Poincare4D/KinkyGeneratorFilling.lean` proves the actual algebraic
topology of attaching an ordinary four-dimensional two-handle. It also
provides a generic actual-adjunction version which can consume a future
globally plumbed child's explicit core map. It does not construct or rename an
abstract decorated product as a kinky handle.

## Concrete ordinary-handle construction

For an actual continuous attaching map
`phi : S^1 x D^2 -> X`, the next space is the existing upstream actual quotient
`Handle.AdjunctionSpace 2 2 phi`. The continuous disk map is defined by the
composition

`F(d) = Handle.cell phi (Handle.coreDiskInclusion 2 2 d)`.

The theorem `ordinaryCoreFilling_boundary` proves exactly

`F(s) = Handle.lower phi (phi(s,0))`

on the boundary, using the actual quotient's `adjunction_coherence`. Neither
the disk nor a nullhomotopy is supplied as an ordinary-handle hypothesis.
`radialBoundaryHomotopy` explicitly contracts the filling's boundary through
`F((1-t)s)`. Consequently `ordinaryAttachingCoreLoop_nullhomotopic` proves
nullhomotopy of this precise actual attaching-core loop in the next space.

`ordinary_attachment_kills_core_class` then proves that the actual induced
fundamental-group map of `Handle.lower phi` kills every class coming from this
marked attaching core circle. Both group maps are those induced by the actual
continuous maps; there is no prescribed abstract group homomorphism.

For a core-projection attaching map, `ordinaryCoreFilling_eq_thicken` identifies
this actual disk pointwise with upstream `Handle.thicken` of the attached cell.
Thus the construction uses the reference handle and adjunction APIs directly.

## General child-core version

`adjunctionCoreFilling i phi core` is the composition of an explicit continuous
child core `core : D^k -> Child` with `adjunctionCell i phi`. The boundary
parametrization equality
`core(s) = i(a(s))` implies, via the quotient relation, that this filling has
boundary `lower(phi(a(s)))`. The explicit radial homotopy and the induced
fundamental-group vanishing are then proved. No immersion or embedding is
needed for this algebraic step, so an immersed child core will suffice once
that actual core is constructed.

The generic version receives the core as an actual map, whereas the ordinary
specialization constructs it from `coreDiskInclusionContinuousMap 2 2`. This
generic map input is not being used to assert existence of a global plumbed
core or a Casson-handle stage.

## Precise remaining geometric connection

The local signed crossing alone does not give a global immersed disk or its
marked double-point loop. The subsequent `ActualKinkLoop.lean` module now
supplies this missing connection at the core level: it selects the explicit
global singular disk, constructs its actual mapped segment loop, and applies
the generic filling here to the actual adjunction of another copy of that
singular disk image. See `research/actual_kink_loop/README.md`.

For a genuine four-dimensional Casson-tower statement, a thickened manifold
stage and the relevant embedded framed attaching region remain to be
constructed. An arbitrary continuous attaching map alone is not claimed to
produce a four-manifold. No constructor in this module assumes nullhomotopy,
contractibility, simple connectivity, standardness, or an extension conclusion.

## Verification

Lean 4.35.0-rc3 builds this module in 2657 jobs with zero warnings. The fourteen
definition/theorem checks in `research/KinkyGeneratorFillingAxiomAudit.lean`
all report only `propext`, `Classical.choice`, and `Quot.sound`. The source
contains no `sorry` and adds no axiom. Commands and source hashes are recorded
in `verification.json`.

The frozen source also passed independent semantic review, direct Lean
checking, and all fourteen repeated axiom checks. The independent report is
`research/kinky-generator-filling-semantic-audit.md`, with evidence in
`research/kinky_generator_filling_semantic/`.
