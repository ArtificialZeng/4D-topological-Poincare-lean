# Actual horn/spatial-neighbourhood geometry — AUTHOR FINAL PASS

`HornSpatialDeformation.lean` is frozen at SHA `bbd6f97deeddff3738775a2021d6d9ab62e73bedc2394da955b1bbc80a375755`. Official435 complete-source compile64282 and fresh author gate87401 both completed exit0, zero diagnostics/warnings. `horn-spatial-evidence/verification.json` is PASS: one complete fresh source, native all 33 compiled constants including private/generated / 13 public declarations, only standard three axioms, 4786 actual recursive headers including Init, 49163 source/config/cache/sidecar SHA entries unchanged. The actual closure imports only Mathlib and its native/tool dependencies, with no project or DifferentialGeometry module. Native/Mathlib caches were reused read-only, not rebuilt; this is author verification, not independent review.

## Original obligation and actual types

Aarhus printed pp295–296 were visually re-read from the saved primary-source images. Theorem A gives compatible horn-family and spatial-neighbourhood germs; its proof calls for a deformation of Δ×M into (Λ×M)∪(Δ×U) fixed on Λ×M and on a smaller spatial neighbourhood. The implemented deformation provides this actual geometric step. No desired deformation or lift is an input.

Namespace `PunctureSmoothing.Microbundle.HornSpatial`. `Simplex n` is **literally an abbrev** for native `Convexity.StdSimplex ℝ (Fin(n+1))`, using its native topology and weights. There is no separately chosen simplex model or homeomorphism certificate. The geometric kth horn is the actual set of points with a vanishing coordinate j≠k, proved closed. The positive-dimensional construction uses `k:Fin(n+2)`, hence handles every dimension n+1≥1. The excluded zero-dimensional case is explicitly proved: `zero_horn_eq_empty` on the native Δ⁰. No empty-horn retraction is silently assumed.

For m=min of the non-k weights, the explicit flow at s∈I subtracts s m from every non-k coordinate and adds (n+1)s m to coordinate k. Equivalently, the implemented all-coordinate formula is

```text
p_j - s*m + (if j=k then (n+2)*s*m else 0).
```

All weights are genuinely nonnegative and their sum remains1. The flow is continuous in both variables, starts at the identity, fixes every horn point at all times, and ends in the horn by an attained minimum coordinate. `deformation_weights` retains its complete native barycentric formula.

## Closed-cover endpoint actually produced

`exists_closed_horn_spatial_deformation` takes any normal spatial space M, a closed C, and open U⊃C. It **constructs** V,F,D with

- V open and C⊂V;
- F closed, closure V⊂interior F, and F⊂U;
- S₂=(horn×M)∪(Δ×F) an actual closed subset;
- D₀=id and D₁(Δ×M)⊂S₂;
- D fixes horn×M and Δ×closure V at every time;
- the original M coordinate is unchanged everywhere, every time.

The Urysohn cutoff is actually constructed: it vanishes on the smaller closed neighbourhood and equals1 outside the intermediate open spatial region whose closure is F. The time in the explicit horn flow is s*cutoff(x). Endpoint membership and both fixed-set formulas are proved on the whole domain.

It is **not** claimed that all of the larger S₂ is fixed. Such a strengthening would generally contradict continuity for a parameter-only deformation at a spatial boundary point with an interior-simplex parameter. Two separate closed spatial levels are intentional and suffice for the original smaller-neighbourhood germ requirement.

This geometric step needs only normality and the given closed/open spatial neighbourhood relation. A collared locally flat M′ can supply C=M′ and U, but a localflat-to-collar existence theorem is not assumed or proved here, and this particular construction does not need one. The normality instance must still be supplied for the actual manifold used by the consumer (the existing metric puncture supplies it).

## Nonvacuity

`exists_fourdimensional_model` is a completely constructed instance with M=(Fin4→ℝ), C its closed unit ball, and U its open radius-two ball. It supplies actual V and D fixing all Δ¹×C, and proves that the midpoint of the native Δ¹ at spatial point (3,3,3,3) **moves** at time1. Thus neither the positive-dimensional horn nor the deformation is vacuous or the identity disguised as an endpoint certificate.

## Closest actual representative consumer

Because this chosen endpoint r₁ leaves M unchanged, the source tangent-microbundle pullback needs no nontrivial spatial transport: pr_M∘r₁=pr_M. Once the given horn and spatial-neighbourhood representatives are genuinely pasted over closed S₂, native `BundleMapRepresentative.pullback`, the literal pullback-composition equivalence, and the actual pullback projection can precompose that map with r₁ while preserving fibre injectivity. No injectivity of the base retraction is needed. Fixed horn and the smaller V give exactly the original required agreement; fixed whole S₂ is unnecessary.

The missing next producer is therefore concrete: from original compatible representative germs on horn×M and Δ×U, construct their maps on the two closed pieces of S₂, an actual common open zero-section neighbourhood on their overlap, and the actual pasted representative over S₂. Native6.6 gives the final continuous/genuine BMR pasting once those actual restricted domains and compatibility are transported. This has not been replaced by an unexplained assumed global representative or a Kan wrapper.

The new closed-Z regular-lift theorem remains valid and useful, but this parameter-only geometric choice does not force using it where direct precomposition is shorter. No full Theorem A/Kan statement, genuine-immersion Theorem B, or open smoothing S2 is claimed from the geometry alone. In particular, because the parameter retraction depends on the spatial point, the same precomposition should not be asserted to preserve derivatives of genuine immersion families.
