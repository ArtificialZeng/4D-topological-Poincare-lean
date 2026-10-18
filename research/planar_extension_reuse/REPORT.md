# Planar closed-disk extension: read-only reuse audit

Result: **usable as stated; official Lean 4.35.0 verification PASS**.
No compatibility patch was required. No reference source, canonical source,
project configuration, aggregate or main verification record was changed.
Only ordinary generated reference-cache objects and this research evidence
were written. No incomplete namespace shadow directory was created.

## Exact contract

The actual reference alias `Schoenflies.Plane` is
`EuclideanSpace ℝ (Fin 2)`; this identity is checked by `rfl` in the probe.
The target statement at `Topology/Homeomorph/PlanarExtension.lean:91` is:

```lean
OpenPartialHomeomorph.exists_homeomorph_eqOn_closedBall
  (e : OpenPartialHomeomorph Schoenflies.Plane Schoenflies.Plane)
  (x : Schoenflies.Plane) {r : ℝ}
  (hr : 0 < r) (hs : Metric.closedBall x r ⊆ e.source) :
  ∃ F : Schoenflies.Plane ≃ₜ Schoenflies.Plane,
    Set.EqOn F e (Metric.closedBall x r)
```

It preserves the entire pointwise parameterization of the closed disk,
including its boundary. The supplied open partial homeomorphism provides
a genuine inverse on its whole specified source. For application, construct
that actual map and prove the complete closed-ball source inclusion.
There is no orientation hypothesis and no extra Jordan-curve, manifold,
framing, extension or isotopy input for this closed-ball specialization.
The radius must be strictly positive.

The conclusion supplies a global plane homeomorphism. It gives no compact
support, prescribed outside values, quantitative displacement, ambient
isotopy, three-dimensional pair comparison or Kirby framing conclusion.
No such additional property can be read off from `EqOn` alone.

## Complete target proof and concrete inputs read

I read the complete 116-line target, the full four DifferentialGeometry
direct inputs, and the bundled Jordan–Schoenflies endpoint. Concrete direct
imports are `Homeomorph.ClosedExtension`, `Homeomorph.SubsetImage`,
`PlanarJordan.CompactRegion`, `PlanarJordan.AmbientExtension`, and
`Mathlib.Analysis.Normed.Module.Ball.Pointwise`.

The general compact-region lemma first maps the Jordan frontier through the
actual open partial homeomorphism. The bundled relative Jordan–Schoenflies
result extends its exact boundary homeomorphism. Compact-region separation
then identifies the images of the complete closed region from their common
frontier and nonempty interior. The difference between the resulting map
and the desired map is a self-homeomorphism of the closed source region,
fixed on its frontier. `Homeomorph.extendById` proves whole-space continuity and
both inverse identities for that correction on the plane. Composing it
with the boundary extension gives equality on the whole closed region.

For a positive-radius closed ball, compactness, nonempty interior and its
Jordan sphere frontier are supplied internally. The circle-to-plane Jordan
lemma uses the actual complex/Euclidean isometric coordinates. No disk
extension assumption is added at this final specialization.

The further `exists_homeomorph_eventuallyEq` endpoint, also checked, yields
both forward germ agreement at an actual source point and inverse germ
agreement at its image. This does not add quantitative or support control.

## Actual official compilation and transitive axioms

The normal official project command built the requested target and its
resolved dependencies successfully: **2,652 jobs, exit 0**. Details and the
actual command are in `build.log` and `build-result.json`. All 138 reference
sources in its true recursive header closure have objects in the ordinary
reference build cache. The dependency build emitted existing module-system
import suggestions; no source was patched to silence them.

A subsequent direct compilation of the complete original target source
had **exit 0, zero diagnostics and zero warnings**. The exact contract probe
and six actual `#print axioms` queries also exited 0 with no warnings:
all four target public statements, the bundled relative Jordan–Schoenflies
endpoint and `Homeomorph.extendById`. Each depends only on
`propext`, `Classical.choice`, `Quot.sound`.

Actual source-header resolution covers 4,142 Lean sources, including 138
reference sources. The before/after direct-source-and-axiom gate tracks
4,178 source/config/checker hashes, all unchanged; 33 configuration files
are included. Hidden package candidates are excluded. There are no
unresolved imports, and the comment-stripped reference closure has no
`sorry`, `admit`, `axiom`, `sorryAx` or `unsafe` tokens.
The initial dependency build is separately recorded; the before/after hash
gate applies to the subsequent direct-source and axiom checks.

Target source SHA256:
`63b4d8e37df795f7e979666c5171eedaa9ffe2a23addce0c76e931e5c7b91f33`.

Evidence: `verification.json`, `header-sources.json`,
`source-hashes-before.json`, `source-hashes-after.json`,
`direct-source.log`, `target-axioms.log`, `AxiomAudit.lean`, `environment.json`.
Reproduce the focused gate with
`python3 research/planar_extension_reuse/verify.py` after the recorded normal
Lake dependency build.

## Consumer obligation

The useful next input is an actual planar open partial homeomorphism for
one full transverse closed disk, with a proved closed-ball containment in
its source. Complex coordinates may be transported by the existing real
orthonormal-basis isometry, preserving the exact disk and its radius.
This audit proves that the reference theorem is formally reusable. It does
not assert that a particular future cut-foot map already satisfies those
input obligations, or that the resulting extension completes a Kirby or
Casson comparison.
