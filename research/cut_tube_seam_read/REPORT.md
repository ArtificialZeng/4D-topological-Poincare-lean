# Actual full-parameter cut-tube hemisphere readings

Author: `supported_avoidance`. These three proof sources consume the canonical467 environment, including the independently checked actual cut-plane roof. They do not edit canonical, reference, configuration, or earlier frozen proof sources. All dependencies outside this batch are canonical; there is no short-name copy of a canonical module.

## Exact final statement

Let `negative` be the plumbing sign and `b` the selected cut-tube endpoint (`false` left, `true` right). Let `τ : unitInterval`, with `τ < 1/4`. The original cut-tube time is `T=τ` on the left and `T=1-τ` on the right. Let `w` be **any point of the original entire closed complex transverse disk**, and write `u=Re w`, `v=Im w`. Define

```
s = 1/2-2τ,
a = 1-Re(gamma s u),       Y = Im(gamma s u),
rho = sqrt(a²+Y²),         R=1/4, r=1/8,
L = 1-(1-R)*rho*(1-a)/(rho-R*a),
nu = pi/2 + (if b then 1 else -1)*epsilon(negative)
             *(1-2*smoothstep(s))*u/2 + v.
```

Under the explicit coordinate-domain conditions `a > 0` and `|Y/a| ≤ 3`, `sphereTube_end_chart` proves the literal actual equality

`CocoreSphereChart.chart negative b (Y/a,(r/L) • Circle.exp nu)`

`= CutTubeBoundary.sphereTube negative (endParameter b τ,w)`.

The source also derives the actual target-hemisphere membership and the exact value of the original `chartHomeomorph.symm` in `sphereTube_end_mem_hemisphere` and `sphereTube_end_inverse`. Neither a coordinate-germ equality nor a local-inverse/embedding conclusion is a hypothesis. Both real and imaginary parts of the **complete closed disk**, including its circle edge, are preserved. The normal radius is genuinely `r/L` and is not reset to the endpoint radius `r`.

The inequalities are the currently explicit coordinate domain; this batch does not yet derive a uniform time strip on which they hold.

## Proof chain

1. `CutTubeQuarterRead` proves public first/last quarter readings by unfolding the actual two nested `Path.trans` compositions. Their rescaling agrees with the old private `CutGeneratorFold.quarter1/quarter4` proofs; the new source does not use private declarations. `endOutside` is an actual original half-outside point. The outside times are `1/2-2τ` and `1/2+2τ`, not the quarter-path variable. `cutTube_end_read` restricts the proved full transverse-family reading to the literal old complex-disk coordinate map.
2. `HemispherePhysicalRead.cutCross_half_coordinates` substitutes the unchanged actual `halfCollarHomeomorph.symm` direction and normal coordinate into the old `cutCrossHomeomorph_collar_coordinates`. Its positive long radius is the original `R*(1+3*time)`.
3. `CutTubeHemisphereRead.endOutside_vector` proves the actual base vector is `(if b then a else -a)+iY`, using the exact reflected gamma on the right. `outsideParameter_normalAngle` proves the full phase formula from the original smoothstep expression, for both plumbing signs and both endpoints. The canonical cut-plane roof theorem gives the closed `L` formula, and its equality to the actual long radius proves `L>0`.
4. `cutTube_end_physical` derives the entire signed physical pair directly from that chain. The real sphere point is the normalization supplied by the old `ballTube_boundary_formula`.
5. The physical-reading lemma undoes the **whole actual** right `signedSwap negative`, including both possible conjugations. Its two inverse-chart ratios cancel the common **positive** normalization: height is `Y/a` and normal is `N/L`. Positivity of that normalization is proved from the actual S3 point and its normalization equation. The actual tube consumer supplies the physical equation; it is not a requested hemisphere equality passed in as a hypothesis.

## Files and public declarations

- `CutTubeQuarterRead.lean`: 7.
- `HemispherePhysicalRead.lean`: 5 (plus a kernel-checked private normalization helper).
- `CutTubeHemisphereRead.lean`: 13.

Total: 25 named public declarations. Exact frozen source hashes are in `source-freeze.json`.

## Reproduction and scope

Run `python3 research/cut_tube_seam_read/verify.py`. The author gate generates fresh objects for all three entire sources in dependency order, then checks every public declaration's axioms against the three standard axioms. It checks the actual recursive import-header closure, source/configuration and frozen hashes before/after, zero diagnostics/warnings, forbidden proof escapes and unresolved imports. The machine result is `evidence/verification.json`; this author result is distinct from independent peer review.

The result is an exact actual-chart reading, with actual membership and inverse values. It does not yet extend the tube to negative time as an openly embedded 3D source, identify a neighborhood's whole joining-union membership, prove its boundary locally flat, build a global bicollar, or prove ambient standardness/Kirby/preferred-framing claims.
