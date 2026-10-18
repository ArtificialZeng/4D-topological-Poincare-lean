# Actual tube protected from the retained compact outer collar

Frozen source `formal435/Poincare4D/BoundaryProtectedTube.lean` SHA-256:
`47a7a5a1abc38d8e7c077c3200ee0f415497787585ffabd1a0f017f12bd6ac3a`.
Official Lean 4.35.0-rc3 build passes (3460 jobs, zero warnings). All 22 public
declarations are included in the axiom audit and use only propext,
Classical.choice, and Quot.sound. Six recorded source hashes were unchanged
through final build and audit. No old frozen source or aggregate was edited.

First, `gamma_core_norm_lt_two` proves the actual outside core base stays
strictly below radius 2, using the actual smoothstep and hump bounds. The
retained collar's outside base has radius 3-s>=2. The actual outside
inclusion is injective, so those images are disjoint. The actual local
core misses the entire retained collar by the already proved quotient
separation from localInclusion. Actual path concatenation and the circle
quotient then give `coreCircle_not_mem_collar` and
`disjoint_coreCircle_collar` for the whole actual central circle.

Second, `exists_radius_avoiding_collar` uses the actual previously selected
BoundaryPeriodicTube.tube itself, regarded as a continuous map into the
whole Space. The collar range is closed. The inverse image of its complement
is an open neighborhood of the entire compact central circle. The actual
generalized tube lemma gives one transverse neighborhood; its inherited
metric ball produces a positive delta strictly smaller than the old radius,
whose whole closed disk avoids the collar for every circle parameter.
This step neither assumes whole-tube disjointness from core disjointness
nor uses an unexposed range-in-periodicFamily specification of the chosen
old tube.

The selected `radius`, `tube`, and `interiorTube` are actual strict
restrictions of that actual old tube (`tube_eq_original`). The new tube
has `isClosedEmbedding_tube`, exact `tube_center` equal to
BoundaryPeriodicFamily.coreCircle, and `isOpenEmbedding_interiorTube`.
`disjoint_tube_collar` compares the entire actual Space-valued tube image
with the entire retained compact collar image, rather than just with its
outer marking.

This proves a protected attaching solid torus. It does not assert a parent
four-dimensional inward collar, finite attachment manifold recognition,
smooth rounding, a zero-framing comparison, or a Casson-handle conclusion.
