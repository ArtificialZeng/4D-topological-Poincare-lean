# Actual global formal seed

Task: CX-ACTUAL-PUNCTURE-GLOBAL-FORMAL-SEED. Owner: Codex/root.
Consumer: the actual finite/perforated Lashof realization stages on the original
puncture, after the `global_s2_consumer_map` identified this bookkeeping gap.

`ActualGlobalFormalSeed.ofOriginalBundleMap` turns the same given tangent
bundle-map representative into the existing `FormalRepresentative P M Q univ`
for an arbitrary parameter space P. The spatial domain is all M; the base is
the original f at the original spatial point; the total source is exactly the
inverse image of the original F.source and the map is exactly F.toFun on the
original physical tangent pair. No regular map is a premise or conclusion.

`exists_actual_puncture_global_formal_seed` directly consumes the previously
proved `nonempty_actual_puncture_formal_immersion` in stable435. It retains the
original puncture subtype topology and Mathlib's native induced charted-space
instance. No global PL or smooth structure is assumed. The induced instance
appears explicitly as a let in the theorem, not as a new hypothesis.

Dependencies reused: original stable435 `FormalImmersionSeed`,
`MicrobundlePullback.pullbackIdentityGermEquiv`, bundle-map composition, and
the existing `RebaseRepresentative`/`FormalSpatialGerms` machinery. This is an
adapter of those proved objects, not a new proof of tangent triviality or S2.
Mathematical correspondence: Lashof's formal input to the realization problem;
the actual seed's prior geometric dependencies remain those of stable435.

Actual official Lean 4.35.0: one new module compiled, exit 0, zero warnings.
All six public queries use only propext, Classical.choice and Quot.sound.
Exact command, source hash and compiler output are in evidence/compile.json
and evidence/compile.txt. No dependency rebuild was performed.

The remaining work is the actual regular realization: finite perforated stages,
compatible exhaustion and hole removal. This result does not establish any of
those, or the full Poincare theorem. No separate module-level peer gate is
required for development; review with the assembled realization milestone.
