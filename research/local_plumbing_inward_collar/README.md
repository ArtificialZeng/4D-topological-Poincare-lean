# Actual local inward collar

Frozen source: `formal435/Poincare4D/LocalPlumbingInwardCollar.lean`, SHA-256 `06b4c04c20cfd4484121b6c9d63a444482f0bb3ec152eaf8585c035fdee73745` (642 lines, 80 public declarations).

Actual Lean 4.35.0-rc3 build: 3425 jobs, zero warnings. Fresh direct-source check and all 80 public axiom queries succeeded with zero warnings; only `propext`, `Classical.choice`, and `Quot.sound` occur. Source hash was unchanged.

For every positive r, `collarHomeomorph` is an explicit actual homeomorphism from `Ico 0 1 × Icc (-r) r × Phase × Phase` onto the physical closed plumbing cross with outer radius 2r after removing its two axes. Its inverse reads time from the smaller image radius, recovers signed lateral radius from the difference divided by 1+t, and normalizes both actual nonzero complex coordinates to recover their phases. The full map is continuous and genuinely injective.

The actual inward map equals the original local homotopy with coefficient 2 on its actual initial lateral point. It commutes with both signed swaps. On every point of each whole port face it fixes the base radius and contracts only the normal coordinate, exactly matching the outside map.

At the actual radii r=1/8, R=1/4, `localCollarHomeomorph` gives an actual LocalPatch homeomorphism onto the complement of the physical axes. This image is open relative to the actual local patch, including its lateral/port boundary. The strict-time, strict-lateral subset has a separately proved open ambient image; angular windows then give genuine four-dimensional open charts in the whole actual plumbing quotient away from port faces.

This local module alone does not assert that a two-piece quotient collar has already been assembled at its ports, nor that it gives the parent attachment manifold charts. The subsequent global module must establish that separate descent and inverse.
