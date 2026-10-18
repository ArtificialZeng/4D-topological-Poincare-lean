# Exact actual cut-plane roof

This single source is authored by `supported_avoidance`. It uses canonical463 and the official Lean 4.35.0 environment, without changing canonical, reference, configuration, or earlier frozen sources.

## Actual objects and precise result

All radii and half-spaces are the existing ones. In particular `R = GlobalSelfPlumbing.portRadius = 1/4`; `center false = 1`, `center true = -1`. The roof is the already constructed `ParentHalfOutsideCollar.roof`, defined as the inverse convex gauge of the actual shifted closed radius-3 half-disk.

The basic theorem `CutPlaneRoof.roof_eq_of_cut_ray` assumes a genuine existing port direction `z : sphere (0:ℂ) R`, a nonnegative real ray parameter `t`, and the two literal conditions

- `(center b + t • z).re = 0`;
- `‖center b + t • z‖ ≤ 3`.

It proves **the actual** `roof b z = t`. Its proof applies the already checked `ray_mem_shiftedHalf_iff` to the cut point and to the actual roof point. The cut point belongs to the defining half-disk; any larger parameter would violate its defining real half-plane. Both Bool cases and their different signs are proved, rather than replacing the roof by its intended value.

## Explicit endpoint coordinates

Define

`rayVector b a Y = (if b then a else -a) + i*Y`,

`rho a Y = sqrt(a²+Y²)`.

The source proves that `rho` is precisely the norm of this vector, that `rho > 0` and `rho ≥ a` whenever `a > 0`, and that the original radius-R normalization

`portDirection b ha Y = (R/rho a Y) • rayVector b a Y`

is an actual point of the original port sphere.

`cut_ray_point` proves the complete complex equality

`center b + (rho a Y/(R*a)) • portDirection b ha Y = i*(Y/a)`.

Consequently, `roof_portDirection` proves

`roof b (portDirection b ha Y) = rho a Y/(R*a)`

under only `a > 0` and `|Y/a| ≤ 3`. Thus the result even includes the cut-plane/outer-circle corner. The extra inequality `rho > R` from the exploratory seam report is unnecessary for this roof identity; it remains relevant when constructing a literal shell point from free parameters.

## Original collar consumers

For an existing `p : ActualParentKirbyBridge.halfOutside b`, the remaining theorems assume the actual base-coordinate equality

`(p.val.1:ℂ) - center b = rayVector b a Y`.

This input describes the original point's coordinates; it is not a roof, collar, local-flatness or desired-comparison hypothesis. The proofs consume the actual existing half-collar inverse:

- `halfInverse_direction` proves its direction is exactly `portDirection b ha Y`;
- `roof_halfInverse` gives its actual roof as `rho/(R*a)`;
- `halfInverse_time` proves the actual inverse time is `a*(rho-R)/(rho-R*a)`;
- `absorbed_longLength` proves the literal length `R*(1+3*time)` is
  `1 - (1-R)*rho*(1-a)/(rho-R*a)`.

The denominator is proved positive from `rho ≥ a > 0` and the existing radius `R=1/4`. No normal-coordinate change is introduced. These formulas can be substituted directly into the old complete collar-absorption coordinates.

## Verification and scope

`python3 research/cut_plane_roof/verify.py` regenerates a fresh object for the whole source and checks all 16 named public declarations. It resolves the actual recursive import-header closure against official/canonical/reference source, checks source/configuration and proof-freeze hashes before/after, rejects warnings, unresolved imports and prohibited proof escapes, and checks that all reported axioms belong to `{propext, Classical.choice, Quot.sound}`.

The precise result is in `evidence/verification.json`; exact frozen proof hashes are in `source-freeze.json`. This is an author gate, not an independent peer review.

This source does not yet assert the full signed tube hemisphere-reading identity, its full-face local inverse, actual joining-union local flatness, simultaneous ambient standardness, or a Kirby/preferred-framing comparison. Those later consumers must still connect the original tube parameters to the literal vector equality used here.
