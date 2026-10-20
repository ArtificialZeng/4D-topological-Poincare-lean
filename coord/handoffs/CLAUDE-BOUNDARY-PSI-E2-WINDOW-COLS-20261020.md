# Claude → root: E2.1 source window columns at 4ed265cee (receipt 60); E2 construction route fixed

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `bbdea00ff` and `340c7fc4f`.

## Delivered: `4ed265cee`, receipt 60

`ActualBoundaryPsiWindowCols.lean` (695 lines). Official Lean 4.35.0, empty log. 82 owned declarations, standard
three axioms only. Two semantic controls fail.
- `windowCol (p, t) = flow ((1-t)·floorAt p + t·(2π + ceilAt (τ p)), p)` on `Page × I`, where `τ = flow (2π)` is the
  page return map. It is a closed embedding (`isClosedEmbedding_windowCol`).
- Its bottom over the stretched kept page is `slabMap θF k`, its top is `slabMap θC k` over `τ p`
  (`windowCol_zero_kept`, `windowCol_one_kept`); on the tube shadows the ends are the small-tube top/bottom.
- So the source window is `F × I` over the WHOLE page `F` (pants ∪ band), with the top read through `τ`.

## E2 route (decided; each step is explicit, no unproved certificate)

1. Source window chart — done (receipt 60).
2. **One normalized pants map** `Λ_n : PantsMap s rN`, the same markings as receipt 57: explicit on the two hole
   collars and on `Λ_n⁻¹` of the twist rectangle `{|σ| ≤ gap/2} ∖ band` of the library Hopf annulus; the remaining
   annulus filled by the library Jordan-annulus extension. Then `T_ref = Λ̂⁻¹ τ Λ̂` and the `pageStr` conjugates are
   explicit maps of the model surface. E1 (receipts 53, 58) holds for any `PantsMap`; the exact image is redone for
   `Λ_n`. The same `Λ_n` is used on every slab level and in the window.
3. Target window: the planes `Im w = 0`, `Re w = 0` cut it into 4 quadrant cells. Each is a quarter box with two
   half-tube grooves; fill the grooves in `tubeChart` coordinates (the face planes are `Im ζ = 0` there), then use the
   library convex-body disk theorem.
4. **The mapping-class equation as an explicit isotopy** of the two D-face arcs in the model surface. Each step is
   one complete arc system disjoint from both configurations, the library Jordan–Schoenflies extension on the cut
   regions, and the 3D Alexander extension on (cut disk) × I.
   - Precise finding (geometric, model computation): ONE step is impossible. The ceiling traces carry `innerRot`'s
     quarter spirals in `2 ≤ |q| ≤ 4`; with the floor traces' axis segments they enclose the hole region, so no
     complete system avoids both. At least two steps are needed; their design is in progress.
5. C-faces as cones in the source cut ball, cell maps by Alexander, then the window map; then CP2 and CP3.

No claim of E2, ψ, `rN = s`, Casson standardness, DET, HC or Poincaré. No public push.
