# Actual original-W simultaneous three-stratum correction

This is a producer on the SAME original capped cobordism and the SAME original
critical fibre. `ActualJointCorrections` constructs the literal interior,
bottom and top corrections and their compact supports; it derives containment
in the original handles and all support disjointness from the original family.
The interior model `fiveModel` is transported back to the native Icc model by
the existing linear coordinate equivalence, without changing the charted space.

`ActualJointPatch` constructs `jointFunction A = g + sum(correction A)` over all
three original finite strata. It proves joint native smoothness, endpoint one
equal to g, one common compact spatial support, unchanged values outside it,
uniform-in-time local equality on every original closed handle/half-handle,
native spatial mfderiv equality, compact sublevels, and compact JOINT sublevels
over each compact real parameter interval. Empty strata and multiple critical
points with the same value need no extra premise.

`ActualJointPatchProducer.exists_actual_joint_smooth_compact_perturbation`
constructs A by the actual DS072 producer, then constructs the entire family.
Its original inputs are F, c, eta>0, native smoothness of g, and compactness of
the original g-sublevels. It does NOT assume a correction, support certificate,
disjoint-support family, local model equality or resulting properness.

Dependencies and credit: DeepSeek DS072 `3f298545` produces original simultaneous
roundings; DS074 `3f53a4e3` produces the actual interior correction and compact
chart-ball containment. Codex `fb4ca9ce` produces the actual end corrections;
`1e7a00d2` supplies the generic finite-patch engine; original handle separation
and native atlas are reused. Prior geometry is not reclaimed as new work.

Official Lean4.35 compiled the three mathematical modules and Audit. All27
owned declarations, including generated/private, use only standard three
transitive axioms; the gate rejects new axioms, unsafe/partial/implementedBy.
Failed initial author builds are preserved, and only exact current-hash success
receipts are final. This is not a full historical dependency rebuild.

Next consumers: actual on-support and off-support moving-strip regularity,
the original full upper-level comparison, and subsequent proper handle calculus.
No Whitney cancellation, 2/3 geometric cancellation, W product, DET or original
Poincare theorem is concluded here. Semantic review is separately recorded;
no human-expert validation or canonical-main full rebuild is claimed.
