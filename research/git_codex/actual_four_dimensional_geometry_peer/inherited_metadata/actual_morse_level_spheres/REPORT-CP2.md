# Actual belt-sphere normal product in its original level

AUTHOR_VERIFIED, official Lean4.35. Six mathematical modules plus cached-module
all-owned audit compile with **zero warnings**. **82 owned declarations total**,
including CP1's36, private/generated included; only the standard three axioms,
no owned axiom/unsafe/partial/implementedBy. Exact receipts: verification-CP2.json.

## Actual construction

For SAME original `MorseChart D`, r=min(D.R,D.smoothRadius)/4 is positive. The
map on the genuine open normal ball times the old reference unit sphere is

    (x,v) ↦ D.χ (recombine hk x (sqrt(r²+‖x‖²) • v)).

No desired tube or framing is supplied. Its Morse norm squared is r²+2‖x‖²,
so every point for ‖x‖<r lies within BOTH original chart radii. The original
normal-form identity proves exact f=c+r²/2 membership.

`beltTubeSet D` is defined INDEPENDENTLY by original inverse-chart target,
Morse norm bound and negative-coordinate bound in that literal level. It is
not defined as the image of the desired map. It is open. The actual inverse
projects to the original negative coordinates and divides positive coordinates
by sqrt(r²+‖negative‖²). The level equation proves that direction has norm1.
Both inverse laws and both continuous maps are proved.

`beltTubeHomeomorph D` is thus an actual product homeomorphism onto this open
neighborhood. Its zero section is EXACTLY the existing `beltSphereAt D`, i.e.
the original `closedHandle D ∘ beltSphereInclusion`, with no change to the
handle, sphere, cap or W. `indexTwo_belt_product_neighborhood` has normal factor
EuclideanSpace R(Fin2) and sphere CellBoundary3, giving the true rank-two
TOPOLOGICAL normal framing of the five-dimensional index-two handle belt S².

The actual JointFamily consumer retains every tube point in the original
native interior and original band; band follows from exact old belt energy,
not an unrecorded claim that the whole chart target is in the band. The normal
fiber rank at an actual index-two point is proved.

`beltTube_ambient_smooth` additionally proves the literal ambient vector-product
formula is C∞ near every point of this actual tube. It does NOT infer that a
level-valued map is smooth from smoothness of inclusion. The other author's
actual fulllevel factor criterion can consume it when real global regularity
hypotheses are available; these are not automatically true at the local belt
energy because other critical points could occur elsewhere.

## Explicit remaining boundaries

The source sphere dimensions and normal products are real geometric inputs.
They do not establish algebraic or geometric duality, intersection pairing,
Whitney disks/moves, index2/3 cancellation, proper product or Poincare. The
fundamental group of a common intermediate level has not been identified with
that of W. A negative-side index-three attaching normal product is a separate
useful next geometric producer, not silently inferred here.
