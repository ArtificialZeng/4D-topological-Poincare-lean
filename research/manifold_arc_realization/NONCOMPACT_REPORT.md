# Noncompact ambient manifold batch — author result

Frozen author result, 2026-10-17. The official Lean 4.35 run completed with all
nine complete sources freshly rebuilt, nine empty diagnostic logs, and all 22
explicit public declarations/named instances checked using only `propext`,
`Classical.choice`, and `Quot.sound`. Current source hashes still equal the
precompile hashes. See `noncompact-progress.json`, `source-freeze-noncompact.json`,
`AxiomAuditNoncompact.lean`, and `noncompact-axioms.log`.

The geometric core is
`Poincare4D.ManifoldArcRealization.exists_whole_local_manifold_arc_chart`
in `LocalExponentialArc.lean:132`. Given a smooth Riemannian metric and a smooth
regular arc injective on `[0,1]` in a Hausdorff smooth boundaryless four-manifold,
it constructs an actual partial diffeomorphism containing the whole compact arc
and one uniformly positive closed normal box. The actual local exponential is
used only on its open existence domain. Neither ambient compactness, complete
metric, complete geodesic flow, nor a prescribed tubular chart is assumed.

The remaining sources consume this chart through actual endpoint matching,
relative Casson move, normal-immersion preservation, piecewise disk clearing,
finite-family clearing, and a single proper compactly supported smooth regular
homotopy. The strongest endpoint is
`Poincare4D.ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing.exists_finite_family_regular_clearing`.
Its printed full type has no `CompactSpace M`. The source surface model may have
boundary; the ambient model is boundaryless. Existing explicit disk-position,
local endpoint, finite-hit and normal-crossing hypotheses remain. In particular,
this is not a proof that arbitrary weak Whitney disks automatically supply all
of those inputs. `CompactlyCoherentSpace M` remains in the pasting consumer.

Reproduction uses `build_local_exponential_reference.py` for necessary reference
objects and `check_noncompact_chain.py` for the own-source chain. Read-only
reference sources were not changed. Minimal necessary coefficient identities
were extracted into `LocalMetricCoefficients`, `LocalMetricIsometry`, and
`LocalMetricTransition`, with exact original hashes/markers in
`local-metric-extraction.json`. Independent full-source compatibility copies
handle Lean 4.35 API changes; the final freeze records their hashes. An abandoned
larger curvature-bound import branch did not compile and is not claimed as a
validated dependency theorem. The final local-exponential branch did compile.

This evidence is an **author fresh-own-source gate**. Previously compiled
research/reference prerequisites were reused. It is not independent review,
canonical integration, or a fresh recursive-header/configuration hash audit.
No canonical, synced source, or original reference file was edited. The nine
Lean sources are now frozen; no further dedicated finite-family expansion is
being undertaken in this batch.
