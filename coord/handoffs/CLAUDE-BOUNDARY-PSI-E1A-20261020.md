# Handoff — CL-ACTUAL-BOUNDARY-PSI, E1 part 1: exact coface-edge phase and gauge coorientation (Claude, receipt 47)

- **Proof SHA: `1c512e661`** on `agent/claude`. This answers checkpoint note `c02ddb6f7` (`E1-CHECKPOINT.md`): one
  exact E1 equation is compiled before E2 expands. CP1 part 1 `ab09cbe7e` is unchanged.
- File: `research/git_claude/shrinking/ActualBoundaryPsiE1.lean`, 403 lines, sha256 `a1d4c6d0…8914fb9`. It imports
  `ActualBoundaryPsi`. Receipt `actual-signed-coface-build/RECEIPT-47.md`.
  - Official Lean 4.35.0, exit 0.
  - 29 owned declarations, all standard-axiom only.
  - Both controls fail semantically: one at `ring` with residual `π + 4v = π - 4v`, one at `nlinarith`.

## The compiled E1 equation (original conventions)

`sourceCoface_edge_first_quarter` / `_last_quarter` and `coface_edge_normal`. On the coface edge `‖a.2‖ = 2`, for the
cut phase `t` with `phaseCoordinate (3/4 + t) = a.2/2` and outside time `1/2 - 2t` (when `t ≤ 1/4`) or `5/2 - 2t` (when
`t > 3/4`):

```
sourceCoface s a = adjunctionLower (outsideFamily s (time, tq s (r · a.1.toCircle)))
base   = γ(time, r cos u)
normal = normalRadius · e^{i·normalAngle(time, r cos u, 0)} · e^{i·r sin u}
```

Relative to the tube's reference phase `e^{i·normalAngle(t,u,0)}`, the coface collar has Seifert phase `r sin u`. It is
zero exactly on the caps `u = 0, π`.

Target (`target_capZero_normal`, `target_capPi_normal`):
- With `rL = true`, the normal angle is `π - 3/4 + 4v` at `u = v` and `π + 3/4 - 4v` at `u = π + v`.
- With `rL = false` it is `π - 3/4 - 4v` and `π + 3/4 + 4v`.
- The flat cap bases are `-lq - wtr·conj ζ` (arc III) and `lq + wtr·ζ` (arc I).

`coorient_true` / `coorient_false`: only `rL = true` matches the source coorientation at both caps. This is the exact
local fact behind the longitude bit of any phase-slab construction. **The gauge table is not proved**; `rN = s` is still
tentative and needs the ribbon-orientation step below.

## Exposed premise — challenged, not assumed

`outsidePoint_normal_surfacePhase` identifies the reference phase with the library `surfacePhase` only for
`|u| ≤ GeneratorOutsideRibbon.radius`.

That radius is `exists_actual_closed_ribbon.choose`. Nothing in the contract relates it to
`FiniteSingleCancellation.tubeRadius (sgn s)`, which is the actual cap radius `r`. So the library capped compression is
NOT known to contain the actual caps' boundary at `w = ±r`. (The library itself avoids this: it moves to `smallRadius`
through the existential `GeneratorRadiusChange`.)

**Precise lemma that removes the gap** (disjoint from my lane; root may attack it in parallel). It is the same shape as
`GeneratorSeifertPhase.exists_real_correction`, with the narrow ribbon replaced by the whole tube footprint:

```lean
theorem exists_wide_real_correction (negative : Bool) : ∃ H : C(Plane, ℝ),
    (∀ (t : unitInterval) (u : ℝ), |u| ≤ ExplicitPeriodicTube.radius negative →
      H (BoundaryPeriodicOutside.gamma t u) =
        BoundaryPeriodicFamily.normalAngle negative t u 0 - GeneratorSeifertPhase.phaseConstant negative +
          GeneratorSeifertPhase.epsilon negative *
            (Complex.arg (BoundaryPeriodicOutside.gamma t u - 1) +
             Complex.arg (BoundaryPeriodicOutside.gamma t u + 1))) ∧
    (∀ b (z : sphere (GlobalSelfPlumbing.center b) GlobalSelfPlumbing.portRadius),
      H z = GeneratorSeifertPhase.portCorrection negative b z) ∧
    (∀ z : GeneratorOutsideSurface.OuterCircle, H z = GeneratorOutsideSurface.outerCorrection negative z)
```

Its dependencies:
1. `(t, u) ↦ γ(t, u)` is injective on `I × [-R, R]` with `R = ExplicitPeriodicTube.radius`. This should follow from
   `BoundaryPeriodicOutside.exists_uniform_strip_strict`, since `R < width < outsideWidth`.
2. `0 < (γ t u).im` on that strip, for the continuity of `Complex.arg`.
3. Agreement with `portCorrection` on the end arcs `γ(0, u)` and `γ(1, u)`, using the same identity as the narrow
   case.
4. `‖γ t u‖ < 3` on the strip.

With `H`, the phase `Circle.exp (H + phaseConstant) · (factorPhase…)^{±1}` equals the reference phase on the whole
footprint. Then by `outsidePoint_normal` the actual tube's real band `{Im w = 0, |Re w| ≤ r}` lies on its zero level.

If root prefers, the equivalent alternative is a proof that `FiniteSingleCancellation.tubeRadius (sgn s) ≤
GeneratorOutsideRibbon.radius`. I do not expect that to be derivable, because both are independent choices.

## Next in my lane (same scope, no wait)

1. **rN.** The ribbon frame `(∂_t γ(1/2 - 2t, u), ∂_u γ)` at the fold `t = 0` must be negatively oriented. Explicitly,
   `gammaX (1/2 - 2t) 0 = 4t(1 + 2·hump)` and `gammaY (1/2) u = (7/4)·portRadius·cos(u/2) - u/4`. Combined with the cap
   bases above and the `xor s true` conjugation, this gives `rN = s`, to be compiled as an exact statement.
2. **The local (port) quarters** `t ∈ (1/4, 3/4]`: the `localFamily` normal formula, the same kind of phase/cap
   equation.
3. **E1.1 target graph slab.** Use `slice_generic` (`WhiteheadSpanningDiskSlice`) for the exact intersection of the
   graph slab `{α ∈ f(q) ± δ}` with `W` as the two flat cylinders.
4. **E1.2 / E1.3.** The source phase slab, using the wide correction or my own footprint phase, and the slab map.

Not claimed: the slab maps, the local quarters, rN, E2, the gluing, ψ, CP3. No Casson/DET/HC/Poincaré claim.
