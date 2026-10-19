# CX-RADIAL-COLLAR — compact radial collar on the nonnegative half-line

Author: Codex, `/root/boundary_consumer_packet`.

The legal parameter space is the actual subtype of triples `(a,b,L)` satisfying
`0<a`, `0<b`, `a<L`, `b<L`, with its inherited topology. The map is

```
r ≤ a        : (b/a) r
a < r ≤ L    : b + ((L-b)/(L-a)) (r-a)
L < r        : r.
```

The three modules prove the seam equations, explicit inverse obtained by
swapping `a,b`, joint continuity in all parameters and the radius, and a genuine
`NNReal ≃ₜ NNReal`. The interpolation `b_s=(1-s)a+s b` gives an isotopy whose
forward and inverse evaluations are jointly continuous in parameters, time and
radius. Its time zero is the identity, time one is the chosen radial map, and
the entire family fixes every radius at least `L`. Its displacement has
topological support inside the same compact interval `[0,L]` at every time.

No inverse, seam agreement, monotonicity or continuity is assumed. Only the
four strict inequalities defining legal radii are inputs. The auxiliary real
extension is a homeomorphism of `ℝ`, but compact support is asserted only on
the nonnegative half-line.

## Exact consumer API

Import `RadialCollarIsotopy`; namespace
`Poincare4D.PositiveRadialCompactCollar`.

- `Parameters.a`, `.b`, `.outer`, `.swap`, `.interpolate`.
- `radial`, `radial_swap_left`, `radial_swap_right`, `radial_fixed`,
  `radial_le_b_iff`, `radial_diagonal`.
- `continuous_radial`, `homeomorph`, `continuous_homeomorph`,
  `continuous_homeomorph_symm`, `homeomorph_le_b_iff`.
- `isotopy`, `continuous_isotopy`, `continuous_isotopy_symm`,
  `isotopy_zero`, `isotopy_one`, `isotopy_fixed`, `isotopy_threshold`,
  `isotopy_displacement_tsupport_subset`,
  `isotopy_displacement_hasCompactSupport`.

The intended actual HC consumer takes the direction-dependent original
rectangular radius `a=√energy/B`, target radius `b=q.r`, and outer radius
`L=q.R₀/2`. The separate cone producer supplies those inequalities and extends
the direction-dependent family at the cone origin. This module does not claim
the cone pair map, relative original-manifold gluing, a proper h-cobordism
product, or the original Poincaré theorem.

## Verification and reuse

Official Lean 4.35.0: all three sources and `Audit.lean` compile with exit 0 and
zero warnings. The audit queries all 66 explicitly declared owned definitions
and theorems; only `propext`, `Classical.choice`, `Quot.sound` occur.
Exact source hashes, commands and success logs are in `verification.json` and
its referenced receipts. Objects are local ignored cache.

Reused Mathlib: `Continuous.if_le` for parameter-dependent seams,
`convex_Ioo` for the actual interpolated radii, subtype continuity and compact
closed-interval support. No previous local profile/ODE/cone geometry is
reproved. The inherited environment contains larger project object banks for
compatibility, but these sources import only Mathlib and their own modules.

Rebuild from this directory:

```
python3 compile.py RadialCollarFormula RadialCollarHomeomorph RadialCollarIsotopy Audit
```
