# Actual stationary-band exit tangent

FINAL AUTHOR PASS. Frozen source `BandExitTangent.lean`, one private Euclidean-tangent normalization helper and three public theorems.

`third_column_not_mem_derivative_range` proves directly from linear independence of the actual three columns `![A 1, A I, B I]` that `B I` is outside `range A`. The proof uses the real basis `(1,I)` of ℂ and the native last-column/span characterization of finite linear independence; noncontainment is not an input.

`parametrization_tangentPlane_at` identifies the range of `DS z` with the actual manifold tangent plane of `f` at `a.symm z`, for every parameter in `a.target`. It uses the entire actual source-parametrization formula, the inverse partial diffeomorphism's bijective manifold derivative, the real manifold chain rule and the actual Euclidean tangent identifications. It is not restricted to center parameter zero, and the tangent-range equality is a conclusion.

`band_exit_tangent_noncontainment` consumes `PreClearingBandData 𝓘 f σ`, actual smoothness of σ/f/g, strict upper-arc parameter t, and the actual germ `g = σ` at `q = UpperArc.circle t`. The geometric parameter facts `phi q = q` and `q ∉ corners` are explicit inputs to this component and are discharged by the separately constructed parameter geometry in the assembly. `‖q‖=1` and closed-disk membership are internally derived from the proved literal upper-circle formula.

The actual stationary-clean three columns imply `DS(t) I ∉ range D(σ∘radial)(t)`. The real chain rule and the proved bijective radial derivative identify the latter range with `range Dσ(q)`. A second chain rule, the actual φ derivative's injectivity (hence surjectivity in its finite-dimensional equal source/target), `phi q=q`, and the g/σ germ identify that range with `range D(g∘phi)(q)`. Finally `DS(t) I` belongs to the actual f tangent plane by the preceding source-chart theorem. This proves exactly

`¬ ActualEndpointClearing.tangentPlane f (data.a.symm (t:ℂ)) ≤ LinearMap.range (fderiv ℝ (g∘phi) q).toLinearMap`.

No target noncontainment, tangent-range identity, initial ExitData, or corner determinant sign is added as a hypothesis. The already packaged band's corner fields are not used by this tangent argument. The theorem does not construct an exit boundary curve or an ExitData record; those are the other assembly components.

## Verification

- Official Lean 4.35.0 fresh entire own source: empty diagnostic log, no warnings.
- All 3 public declarations queried; all axioms are among `propext`, `Classical.choice`, `Quot.sound`.
- SHA `25869721ea9e5545502c8fe04a2227d0abae0c1ec32507cc1bbf33902fcd3b4d`.
- `band-tangent-evidence/verification.json`: PASS, 13 explicit source/object/config hashes unchanged.
- `BandExitTangent-source-freeze.json`: final declaration inventory and source hash.
- Actual verified filling/parameter and endpoint objects are explicitly reused and hashed. The new source's normal object fallback is excluded. This is an author check, not independent review or a full recursive dependency rebuild.

The original `EndpointTangentRange` method is reused at arbitrary target parameter, without modifying that source. No canonical, reference or previously frozen Lean file was changed.
