# DS126 author result

DeepSeek proved the top physical-end regular-foot halfcorner and its
same-object retained/frontier preimage.

Stage 1: `Poincare4D.ActualTopRegularFootHalfcorner.exists_original_top_regular_foot_halfcorner`
takes the SAME original `R`, `n`, `p : U` and `hp : R.top_function p = R.inputs.level n`,
and internally produces `OriginalTopFootHalfcornerData R n p`: genuine
`chi : FootCoordinates U` obtained from `R.data.top_smooth` and
`R.inputs.top_regular` through the existing RegularLevel product-coordinate
theorem (never an input), a positive `delta`, `e : unitInterval` with
`0<e<1` and `e<=delta`, the wide target-box inclusion, and
`Psi = topHalf U (wideFootInverse chi ...) e (compensatedFootParameters ...)`,
an actual closed embedding whose whole image lies in the ORIGINAL
`R.data.top_neighborhood`. The record states the exact base
`(chi.symm (a+eta-e*t/2,z)).val`, original native time `1-e*t/2`, original
height `R.function (Psi q) = a+eta`, top membership iff `t=0`, bottom
avoidance, exact zero face `top (chi.symm (a+eta,z))`, and prescribed origin
`top p`.

The verified top sign is used: `R.data.top_form` is
`g = f1 + (1-nativeTime)`, so on the top neighborhood
`R.function (topHalf ...) = R.top_function (base) + e*t/2`, and the base
coordinate is `a+eta-e*t/2`. The base map is U-valued because `chi` is a
chart of the open manifold `U`; no containment
`top_neighborhood ⊆ {base in U}` and no ambient source inclusion is assumed.
`topHalf`'s real U membership is carried by `wideFootInverse chi : box -> U`.

Stage 2: `exists_actual_retained_top_foot_preimage` uses only the same `hp`
and `hx : top U p ∈ retainedSet R n`. The upper half-box `0 <= eta` is
genuinely path connected; its image lies in
`A = {level n <= R.function}`, hence in the same original connected component
of `top p`, and `component_subset_retained` supplies retained membership. The
literal preimages are `retainedSet` iff `0 <= eta` and
`frontier (retainedSet)` iff `eta = 0`. The returned `D` keeps the internally
selected chi/delta/e/Psi; no desired embedding, path, component or saturation
certificate is a hypothesis.

Official Lean 4.35 `ActualTopRegularFootHalfcorner-004` and `Audit-003`
exited 0; the primary log is empty. All 60 owned declarations, including the
private compactness lemma and generated structure fields, use only
propext/Classical.choice/Quot.sound and pass the unsafe/partial/implementedBy
and own-axiom checks. `Probe-004` compiled.

No bottom theorem was renamed: the map is `topHalf` with the plus-sign top
form on the U-valued chart. No global arc, relative handle exchange, DET or
final theorem is claimed; the original theorem remains incomplete. This is an
author-compiled candidate, not independent assembled semantic acceptance.
