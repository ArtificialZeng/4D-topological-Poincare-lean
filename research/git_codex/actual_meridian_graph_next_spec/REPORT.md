# After the actual N4b graph: compactly supported local meridian straightening

Bounded source specification only; no Lean changes/recompilation, no model launch, no foreign writes. Original N3 is f63b51e00, N4a is 32fc69c9, immutable N4b target is 48af1ec50. During this read the author sealed N4b proof **686f421ae** and report **36b4290e5**; existing official435 Meridian-001 and GateMer-001 receipts both have exit 0. This audit consumes those author results without claiming a fresh mathematical review or full N4 acceptance.

## Decision: a genuine next geometric leaf exists

Continue the SAME W11 author on **N4c: compactly supported local graph straightening in the original belt tube**, retaining the actual graph h supplied by N4b and both original sphere parameters. This uses only the LOCAL transverse meeting already explicit in N4b, not the still-open global singleton/Whitney/DET N5 producer.

A vector-valued coordinate shear suffices; existing compact local isotopy and native chart extension suppliers handle its support. Do not use a one-dimensional graph theorem as though its graph were E2-valued. Do not claim full fixed-radius attaching-tube matching, normal-framing identity, other-cell protection, cancellation or W product from this leaf.

## Actual inputs to retain

Use precisely the existing native level

```
s := c₂ + (handleRadius (indexTwoChart F p₂ hk2))^2 / 2
X := FullLevel U g s
```

with `bandLevelChartedSpace R₃ A₀.smooth s hs` and the existing actual full-level manifold instance. Let O₂ and T₂ be the original `beltTubeOpen` and `actualIndexTwoBeltTubeDiffeomorph`. Let Os,Ts be N4a's actual cut-level incoming tube transported by the SAME B₃; `σ m := (Ts (0,m)).val`. N4a identifies its entire original closed incoming face with `H₂(L.symm ⟨allCellMap(Θ₃.symm(m,n₃)),_⟩)`. Do not substitute the old-height attaching tube or use Φ's final upper-cut cell image in place of this lower representative.

Use the SAME N4b R and define, on R.target,

```
m(n) := (R.symm n).val
h(n) := (T₂.symm ⟨σ(m(n)), (R.symm n).property⟩).2
```

Existing equations: `m(0)=m₀`, `h(0)=y₀`, `T₂(n,h(n))=σ(m(n))`; actual normal reading ν has ν(R.symm n)=n and R.symm(ν(v))=v. The full generic N4b target also proves smooth h; its **raw target exports only smooth m**. Therefore either consume the generic witness in the same producer or recover smooth h directly from normalCoordinates_smooth and R.contMDiffOn_invFun. Do not pretend that an omitted raw-target conjunct was exported.

## Proposed bounded N4c target

The author should freeze and compile exact Lean types. The following contract uses abbreviations to make the original geometric requirements clear; these are proposed statements, not newly established declarations.

1. Produce a centered native sphere chart

```
ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞
y₀ ∈ ξ.source,  ξ y₀ = 0.
```

It is obtained from the genuine boundaryless S² atlas, then translated in the target. No atlas is changed. Choose positive output radii a,b with `a < ρ`, `a < handleRadius D₂`, closedBall 0 a inside R.target, and h of a slightly larger open disk inside ξ.source. Define `q(n):=ξ(h(n))` on that open disk; q(0)=0 and q is C∞ there.

2. Produce ONE actual level isotopy

```
Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)
```

with joint native C∞ forward and inverse families for ALL real time; `Ψ 0=id`; a single compact support Q contained in `O₂ ∩ Os` (or an explicitly chosen open neighborhood of x₀ inside that intersection); Ψ and inverse equal identity off Q for ALL real time. Require O₂ preservation and preservation of its literal first normal coordinate, forward and inverse.

3. Fix the **whole original belt zero slice**, not just y₀:

```
∀ t y, Ψ t (normalSlice O₂ T₂ ⟨0,h02⟩ y)
       = normalSlice O₂ T₂ ⟨0,h02⟩ y
```

and likewise for the inverse. Support is inside N4a's physically interior Os, so every point of X whose underlying W point belongs to bottom or top is fixed. This is a level isotopy; extension to the surrounding W collar is not yet asserted.

4. Exact marked graph and neighboring-coordinate laws, with all memberships produced. For ‖n‖≤a, ‖z‖≤b and t∈[0,1], require both coordinate points below to lie in ξ.target and the actual belt domain, and prove

```
Ψ t (T₂( n, ξ.symm(q(n)+z) ))
  = T₂( n, ξ.symm((1-t) • q(n)+z) )

(Ψ t).symm (T₂( n, ξ.symm((1-t) • q(n)+z) ))
  = T₂( n, ξ.symm(q(n)+z) ).
```

All displayed T₂ terms carry their actual NormalBall proof and `.val` into X. In particular z=0, t=1 gives

```
Ψ 1 (σ(m(n))) = (T₂( n, y₀ )).val
(Ψ 1).symm ((T₂( n, y₀ )).val) = σ(m(n)).
```

Also express this for each original m in R.source whose actual ν(m) lies in the chosen disk, using R's inverse law. This preserves the original attaching-sphere parameter through the explicit reparametrization m(n); it does not replace that sphere by a newly chosen one.

These are real ambient-in-X diffeomorphisms, with compact support and an exact nearby 4D coordinate law. They go beyond merely renaming the N4b graph.

## Constructive route using existing exact APIs

### A. Native belt-coordinate patch

`DifferentialGeometry.PartialDiffeomorph.extChartAt` (DG `Topology/Manifold/PartialDiffeomorph/Chart.lean:14`) requires a boundaryless model. Apply it to **S² with model 𝓘(ℝ,E2)**, not to the whole halfspace-modeled X. Compose target translation to center y₀ at 0.

Combine ξ with T₂.symm and the normal-ball inclusion to form a native partial diffeomorphism

```
c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞
c (T₂(n,y)) = (n.val,ξ y)
c.symm(n,z) = (T₂(n,ξ.symm z)).val
```

on the exact open patch where all terms lie in their original domains. Restrict its source around x₀ into O₂∩Os. This avoids treating the physical boundary of W as boundaryless; the patch lies in the existing interior tube. PartialDiffeomorph.trans and explicit source/target restrictions suffice; preserve the coordinate equations rather than replacing c with an arbitrary local chart.

### B. Exact LOCAL time shear, with an honest domain

Let D⊆E2 be the open graph-coordinate disk on which q is C∞ and q(0)=0. Build explicitly

```
φ(t,(n,z)) = (t,(n,z - t • q(n)))
φ.symm(t,(n,z)) = (t,(n,z + t • q(n)))
φ.source = φ.target = univ ×ˢ (D ×ˢ univ).
```

This is a C∞ partial diffeomorphism of ℝ×(E2×E2), preserving time. q is only smooth on D; do not claim it globally smooth from N4b. The partial-family API below is designed exactly for this case, so no global extension of q is needed.

Take E=E2×E2, L=ContinuousLinearMap.fst ℝ E2 E2, A={0}×ˢuniv. Since n is unchanged, L is preserved and A is reflected. q(0)=0 proves φ fixes A. Thus the preserving-linear-map and fixed-set hypotheses are explicit algebra, not another geometric assumption.

### C. Produce the compact track, then compactify

Choose a,b smaller if needed. Let

```
Kcoord := {(n,q(n)+z) | ‖n‖≤a, ‖z‖≤b}.
```

This is compact by continuity of q on the compact source disk. Its time track is `(n,(1-t)q(n)+z)`, t∈[0,1]. Because q(0)=0 and c.target is an open neighborhood of (0,0), choose positive margins using continuity so the WHOLE track lies in c.target and the desired physical support patch. Choosing a,b is part of the proof. Do not assume the track containment or pretend an arbitrary old radius already satisfies it.

Consume exactly

`PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map`
(DG `Topology/Diffeomorph/CompactLocalIsotopy.lean:12–35`).

Its inputs are φ, time preservation, L preservation, fixed/reflected A, compact Kcoord, source containment for [0,1]×Kcoord, and track in an open Ocoord. Its output is an all-real smooth Euclidean isotopy and inverse, identity at zero, exact φ tracking on an OPEN neighborhood of Kcoord, fixed A, L preservation, and one compact support inside Ocoord. This directly applies to an E2-valued graph; the scalar graph theorem is unnecessary.

Then consume

`PartialDiffeomorph.exists_isotopy_extension_of_isCompact`
(DG `Topology/Manifold/PartialDiffeomorph/IsotopyExtension.lean:21–36`)

with the native c and this Euclidean isotopy. The supplier produces joint native smooth Ψ/inverse, exact conjugation laws in both coordinate directions, identity at time zero, a compact physical support c.symm''K, and forward/inverse fixed-complement laws. Derive the inverse track identity from bijectivity. A={0}×univ and the c equations give the whole belt-zero fixing. L preservation plus the fixed complement gives the literal normal-reading preservation throughout O₂.

No positive-determinant premise is needed here: the explicit shear already comes with a smooth path from the identity and explicit inverse. This avoids manufacturing a framed normalization assumption.

## Immediate original N3/N4a consumer

The final raw consumer must use the existing original A₀,F,c₂,c₃,p₂,p₃,widths data, then the SAME R₃,B₃,H₂,L,Θ₃,Ts chosen by the N3/N4a producer. At an actual local meeting h₀ plus MeetTransverseAt, produce R,ξ,a,b,Ψ and the exact graph laws above. Keep N5 visibly conditional. Preserve all original marking witnesses; do not ask N3 to rechoose unrelated tubes after Ψ is chosen.

The existing raw N4b convenience theorem chooses its witnesses existentially. To retain full N3 markings, extend/compose the underlying N4a constructor and generic N4b proof rather than destructing the raw target and silently treating its omitted B₃/Φ/Θ₂ fields as outputs. No change to frozen N3/N4a/N4b declarations is needed.

A useful next refinement after graph straightening is the actual attaching-tube germ. For small actual original n₃ and n, write

```
A(n₃,n) := (Ts(n₃,m(n))).val
N(n₃,n) := (T₂.symm A(n₃,n)).1.val
Y(n₃,n) := ξ((T₂.symm A(n₃,n)).2).
```

Shrink an OUTPUT compact product so A lies in the tracking neighborhood. The actual formula is

```
c(Ψ t (A(n₃,n))) = (N(n₃,n), Y(n₃,n) - t • q(N(n₃,n))).
```

At n₃=0, N(0,n)=n and Y(0,n)=q(n). For nonzero n₃, neither N=n nor Y=n₃ has been proved. The actual marked tube is retained through this formula and its inverse; declaring it `(n,n₃)` would hide the next normal-framing/germ comparison obligation. Do not require this refinement in the first bounded N4c checkpoint if it delays the genuinely stronger compactly supported graph result.

## What stays open

| Node | Status/boundary after N4c |
|---|---|
| N4a actual cut-level tube | Existing author proof 32fc69c9; retains full original closed face, radius 9/8·handleRadius and same B₃ |
| N4b actual local meridian graph | Existing author proof 686f421ae; explicit LOCAL transverse premise, not global singleton |
| N4c supported local graph straightening | Proposed next proof above; exact small output radii, support/inverse/physical-end protection |
| Actual normal-tube germ comparison | Must retain N,Y and original n₃; matching to identity normal parameter needs a further genuine argument |
| N4d whole marked handle comparison | Still requires selected-handle shrinking/parameter changes and reinsertion, whole Θ₂/Θ₃ markings, framing, avoidance/protection of other original cells |
| N5 actual singleton intersection | Whitney/DET producer still missing; local graph/shear never proves it |
| N6 actual 2/3 cancellation | Not implied until actual whole marked reference-pair comparison and relative reinsertion are proved |
| Global W product/Freedman theorem | Still incomplete |

Whole-belt ZERO-section fixing is not whole-free-face fixing: nonzero normal parameters may move in the selected patch. Preservation of physical ends on X is not yet a supported diffeomorphism of all W. No ordinary local result should be promoted across these two gaps.
