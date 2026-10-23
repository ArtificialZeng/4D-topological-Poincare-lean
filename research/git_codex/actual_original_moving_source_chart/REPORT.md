# Original right moving source chart

Task `CX-ACTUAL-ORIGINAL-MOVING-SOURCE-CHART`, owner `/root/local_stationary_chart`.
The exact independently authored specification is pinned to
2ba05a34e968f23404bb50595d5103a92ecafdc2. The copied minimal Target is byte-for-byte
identical, SHA25622ff505c99144057aa7965b216c6c27c86982e53244a93a075f947bf7b9d0f0b.
Root additionally requested a same-cM inverse-variation conclusion for future
signed-coordinate work; it is separately frozen in OriginalMovingSourceStrongTarget.

## Exact outputs and fixed inputs

The original input contains only the fixed original B/W/A/E data, normal
products and the fixed ambient Phi with its genuine whole-boundary source
and original disk zero formula. No source chart, successful open domain,
shared open edge, corner sign or framing conclusion is an input.

The stronger theorem constructs one right source chart cM, one open J containing
[-1,1] and one actual open Uchi containing the real closed arc. It gives the
full inverse-axis formula and the original forward clock,

```lean
cM.symm (t : ℂ) = gammaR ((t+1)/2)
cM (gammaR u) = ((2*(u:ℝ)-1:ℝ):ℂ)  -- u : unitInterval
```

and actual source/target membership. On J the original right normal-slice
map composed with cM.symm equals the literal globalHalfDiskMap B.beta on the
real axis. On Uchi this same original right map is ContMDiffOn∞ and MapsTo
the true Phi.target, and Uchi⊆cM.target.

The SAME cM also satisfies the full representative identity

```lean
∀ z : ℂ, cM.symm z =
  CanonicalSphereArcNormal.sphereVariation gammaR ((z.re+1)/2,z.im)
```

This equality is proved from the compact inverse-chart selector's actual
returned function equality. It is not inferred from an intended construction
or an inverse identity outside its domain. It supplies a concrete input for
later imaginary-derivative/orientation transport; this package makes no
unproved sign claim.

The minimal independently frozen target is proved by direct projection of
this stronger result, keeping exactly the same cM/J/Uchi witnesses. The old
left source chart is neither selected again nor modified.

## Genuine missing right-edge proof

`collar_right_expanded` uses the actual SECOND edges of the two original
corner patches. For negative t near zero, cornerSourceZero(0,t)=upper t;
for t>1 near one, cornerSourceOne(0,1-t)=upper t, with the reversed original
clock reduced exactly. The interior interval uses C.right. Thus equality
holds on a genuine open interval past both endpoints.

`beta_right_open` intersects that interval with upper's preimage of interior
B.K. The full original upper edge lies in the lens frontier, so B.frontier_K
retains the entire closed interval. B.eq_open transports the actual collar
identity to the SAME protected B.beta. No extrapolation from a closed-edge
identity or assumed open extension is used.

Right source smoothness and rank are derived from E.edges.F.V with the
existing ribbon_source_smooth/rank proofs. Right injectivity follows from
right_arc and the original clean right arc's injection. Existing
sphereVariation_localDiffeomorph and the compact selector give a right chart.
The short strengthened selector wrapper retains its full hD representative
instead of discarding it; the geometric variation/rank/smoothness proofs are
reused. stationaryClock gives the exact original affine clock and leaves the
imaginary coordinate unchanged.

The common interval J is the intersection of the affine clock's preimage of
the genuine beta right-edge domain with cM.target's real-axis preimage.
The actual smooth halfdisk extension agrees with its upper-lens clock on
all real parameters, so the original right_arc identity proves the shared
open edge.

For each point of the closed real arc, its upper-lens coordinate lies in the
original frontier and lens. Phi.map_source and the given zero formula give
genuine Phi.target membership. Then

```lean
Uchi = cM.target ∩ (originalSphereMap Q S b ∘ cM.symm) ⁻¹' Phi.target
```

is open by actual smoothness on cM.target and contains the closed arc. No
statement about Phi.symm outside Phi.target occurs in this proof.

## Scope and verification

This closes the specified original right source-chart/open-ribbon producer.
It does not prove corner determinant signs, framing extension, a patched
stationary/moving pair, moving-band local invertibility, two-corner gluing,
embedded Whitney disks or DET. Infinite Casson standardness, actual
cancellation and same-W product remain outside this scope; the original
four-dimensional topological Poincare theorem is incomplete.

Both minimal and strong targets were compiled and frozen before Core. The
original sphere chart, affine clock, ribbon derivative proofs and global
halfdisk extension are consumed from pinned unchanged source objects.
No supplier was rebuilt. All source/log/receipt attempts remain in this scope.
StrongTarget001 had a wrong namespace qualification for sphereVariation;
StrongTarget002 fixes the name. Core001 compiled with unused section-variable
warnings in the independent real-axis helper; Core002 explicitly omits those
unused instances. Main001 exposed a subtype reduction in the upper-edge lens
membership proof; Main002 makes the expected type explicit. No target was
weakened or mathematical premise added during these fixes.

Official Lean4.35 uses the inherited 240-second and 5-GiB wrapper. Expanded
raw declarations cover both minimal and strong results. The owned audit
checks exact target/Main/raw types, every generated/private declaration,
transitive standard axioms and safety. Final receipts are recorded in
VERIFICATION.json. Author verification and independent semantic acceptance
remain distinct.

Final gate: ALL16 (5 generated, 0 private), standard-three transitive
axioms and safety PASS. Both minimal/strong frozen target/Main/expanded-raw
type equalities PASS. All seven final modules exit0 with zero warnings.
Both frozen targets remain unchanged; all final source/object/log/environment/
wrapper hashes match the bounded receipts. Raw002 only clarifies the proved
consumer comment inherited from the original specification.
