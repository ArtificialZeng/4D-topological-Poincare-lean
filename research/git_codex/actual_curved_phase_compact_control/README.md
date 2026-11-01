# Compact control of the actual curved-torus phase zeros

Task `CX-CURVED-PHASE-COMPACT-CONTROL-20261101`.
Import `CurvedCompactMain` and open
`Poincare4D.ActualCurvedPhaseCompactControl`.

`actual_curved_phase_compact_control` proves the exact following statement.
For unit complex `beta` with real part zero, any open subset `N` of
`Circle × real` containing `(Circle.exp(pi/2),1/2)` admits `delta>0` such that,
whenever `abs epsilon < delta`, every actual `phaseReduced beta epsilon z v`
zero with `v in [0,2]` lies in `N`. There is no integer frequency parameter in
the theorem or in its phase map, so the same delta controls all phases obtained
from integer frequencies.

`actual_curved_phase_joint_continuity` proves genuine continuity jointly in
epsilon, the independent circle phase and the real vertical coordinate.
`compact_small_parameter_exclusion` is the reusable compact exclusion lemma;
it allows an empty compact set and takes only parameter-zero exclusion.

The producer internally uses the existing actual epsilon-zero unique-root
theorem from phase proof `74aa4378f4e5ffcfc6879c141156315758f7376e`.
The compact domain is the whole `Circle × [0,2]`; intersecting it with the
closed complement of `N` gives the compact exclusion set. The open nonzero
locus and the generalized tube lemma then give the uniform parameter range.

Raw `64e98ec4242381bac423718c215f16709eefe027` has ten immutable files,
including its historical compiled-raw manifest. See `REPORT.md`,
`VERIFICATION.json`, `STATUS.json` and `HANDOFF.md` for the final actual gates
and hosting details. The raw manifest records its original pre-proof state;
the final status is recorded separately.

This packet proves zero localization, not existence or uniqueness of a
perturbed zero. The local parameter implicit-function theorem is a separate
root-owned task. No physical intersection count, integer zero, Whitney,
DET/Casson, or original-theorem completion follows from this packet alone.
Author compilation is separate from independent semantic acceptance.
