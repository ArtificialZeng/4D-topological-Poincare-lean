# Actual weak Whitney boundary realization: entry and current obligations

The relevant primary argument is Freedman, *The topology of four-dimensional manifolds* (1982), pp. 382–383, local text lines 1059–1107. It permits an immersed Whitney disk, a boundary normal section which fails to extend nonvanishingly, and intersections with the auxiliary sphere. Only intersections of the disk interior with the original surface are first removed. No framed embedded interior disk is required here.

The existing `BoundaryWhitneyMove.exists_move_from_boundary_data` still requires an actual map over a neighborhood of **both** model boundary arcs, with the complete stationary-surface inverse-image equation and the actual moving-source patch formula. `FiniteWhitneyCancellation` and `WeakWhitneyComplement` consume this data but do not construct it from a Whitney disk. In particular, the boundary formula at the two crossings and the full preimage condition cannot be replaced by tangent-plane data or mere equality of images.

## First actual construction

`MovingBoundaryChart.exists_moving_boundary_chart` (namespace `Poincare4D.WhitneyBoundaryRealization`) constructs an actual four-dimensional partial diffeomorphism around the whole compact moving boundary arc. Inputs are actual smooth parametrizations `δ, χ : ℂ → ℂ²`, embeddedness of the original `δ` real arc, and linear independence of its genuine columns `[Dδ(1), Dδ(i), Dχ(i)]` along the arc. The map is literal:

`F(z,w) = δ(z) + χ(Re(z)+i Re(w)) - χ(Re(z)) + Im(w) n(Re(z))`,

where `n` is the actual determinant-complement formula. It retains `F(z,0)=δ(z)` and, where the actual shared source curve has `χ(t)=δ(t)`, retains the entire moving sheet `F(t,u)=χ(t+iu)`. Compact inverse-function theory produces one real open chart and a uniform full normal box around the whole arc. No normal field or chart is assumed, and no regularity of an extension across the whole disk is inferred.

## Actual three-sheet corner construction

`LocalWhitneyCorner.exists_corner_chart` constructs the simultaneous corner map

`H(z,w) = δ(z) + χ(Re(z)+i Re(w)) - χ(Re(z)) + S(Im(z)+i Im(w)) - S(Im(z))`.

It preserves the disk zero section, the entire moving sheet on its actual shared real edge, and the entire stationary sheet on its actual shared curved edge `S(Im(z))=δ(z)`. Its derivative is computed from the actual maps. Genuine transverse tangent planes of `χ` and `S`, together with the shared-edge tangent identities, force this derivative invertible. Thus simultaneous corner normal form is an output rather than an assumed ambient chart.

## Precise remaining boundary assembly

The complete `BoundaryData` is **not yet constructed**. The following genuine obligations remain.

1. Normalize the two actual boundary arcs of the Whitney disk into the reference diameter/circular arc, including the source charts of the moving and stationary surfaces. The corner needs their actual shared-edge derivative equalities; these come from literal shared curve germs, not just intersection of images.
2. Patch the two actual corner germs into the moving-arc chart while retaining its entire moving source sheet. The corner correction differs from the moving-arc formula by terms vanishing whenever `Im(w)=0`, so the required relative property has an explicit algebraic mechanism. Derivative invertibility through the cutoff requires a genuine normal quotient sign/gauge choice.
3. Construct the stationary semicircular-arc chart with the same corner germs, and make the two boundary bands agree on overlap. Only a boundary normal trivialization is needed; no extension of this trivialization through the disk interior is required. The paired-intersection orientation condition is the relevant endpoint compatibility and must actually be used.
4. Apply closed/proper original-surface remote-sheet exclusion before shrinking the boundary fibers. Together with actual chart injectivity and complete stationary source parameters, this must prove the entire membership equation `Φ(p,z) ∈ range f ↔ p ∈ fixedArc ∧ Re(z)=0`. Local sheet membership alone is insufficient.
5. Derive the `Patch η → X` actual open embedding from the actual moving source strip and prove its whole parameter equation. This is a source-chart restriction calculation, not an assumption that the desired moving patch exists.

These constructions are boundary-only. They do not assume an immersed/framed extension of the normal collar across the Whitney disk interior and do not yet prove arbitrary Whitney cancellation.
